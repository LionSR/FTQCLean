/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentDistillTower

/-!
# Lemma 15.7 with the bath, and Theorem 15.5 on bath-entangled encoded inputs

`QIn.gram_runsI` (Lemma 15.7 in operator form) and `QFF.statDist_ff_le` (Theorem 15.5 with
feed-forward under coherent noise) take the logical input as a **product with the bath**: the
initial state is `|0⟩ ⊗ Enc_L ψ ⊗ h₀`, and `QFF.statDist_ff_le_of_near` only adds states within a
small `η` of such a product. This file removes the product assumption: computer and bath may start
in any state `∑ₖ |0⟩ ⊗ Enc_L ψₖ ⊗ eₖ` of the code space tensored with the bath (`eₖ` orthonormal),
whose logical part is entangled with the very bath that drives the later noise. The outcome
distribution is within `2 ε (1 + ε)` of the adaptive Born law on the **reduced logical state**
`ρ = ∑ₖ |ψₖ⟩⟨ψₖ|`, with the same `ε` as for product inputs and no dependence on the number of
branches of the feed-forward.

This is what a magic state prepared by a noisy process looks like (an injection encoder fault or
a coherent raw-state error leaves the leaves entangled with the bath), and it is the good-part
half of the in-tower injection of Gottesman's Section 13.4 under coherent noise (audit WP-v8-2);
`FTQCLean.FT.Tower.CoherentEntangledDistill` combines it with distillation.

## The argument

1. **A uniform expansion** (`QEnt.UExp`, `QEnt.uexp_pathOp`, `QEnt.uexp_sum_pathOp`): the good
   part `G` (the fault paths with empty level-`0` image) acts on `ξ ⊗ h` as
   `∑ᵢ runF ξ (Mᵢ) ⊗ Bᵢ h`, finitely many good fault runs `Mᵢ` and bath operators `Bᵢ` **the same
   for every input `ξ` and bath vector `h`** (`QCoh.pathOp_mem_runSpanF` is the span form for one
   input; the bath operator of a faulty location is made outcome-independent by splitting the
   location along its outcome bit).
2. **Lemma 15.7 with the bath** (`QEnt.gramH_goodI`): by `QIn.gram_runsI` for every pair of runs,
   the decoded Gram form of the good part on `Enc ψ ⊗ h` and `Enc ψ' ⊗ h'` is
   `J(h, h') ⟨ψ, E_r ψ'⟩`, `E_r = ∑_{m ↦ r} Kₘᴴ Kₘ`, with the **junk form**
   `J(h, h') = ∑ᵢⱼ κᵢⱼ ⟨Bᵢ h, Bⱼ h'⟩` sesquilinear and independent of `ψ`, `ψ'` and `r`
   (`QEnt.JFactorAt`, transported to the slices of the feed-forward tower in
   `QEnt.jfactorAt_slice`).
3. **The junk identity** (`QEnt.outDistQ_of_jfactor`, `QEnt.sum_J_gE`): on `∑ₖ Enc ψₖ ⊗ hₖ` the
   probability of the record `r` is `∑_{m ↦ r} ∑_x ‖G (Enc e ⊗ vₘₓ)‖²`, `vₘₓ = ∑ₖ (Kₘ ψₖ)(x) hₖ`
   the bath vector of the branch `m`, `e` any unit vector; the ideal probability on `ρ` is
   `∑_{m ↦ r} ∑_x ‖vₘₓ‖²` (`QEnt.recDistI_mix`).
4. **A pointwise sandwich**: `G = U - B` with `U` isometric on clear registers and `‖B‖ ≤ ε`, so
   `|‖G (Enc e ⊗ v)‖² - ‖v‖²| ≤ ε (2 + ε) ‖v‖²`; the decoded distribution of every branch is
   within the factor `ε (2 + ε)` of the ideal one **record by record**. This replaces the scalar
   `c_κ` of `QFF.statDist_ff_le` (the junk form now depends on the branch `κ`, so a single factor
   is not available) and lets the branches be glued by causality (`QFF.FFNoise.pathOp_apply`).

## Main statements

* `QEnt.gramH_goodI`, `QEnt.jfactorAt_slice` (**Lemma 15.7 in operator form with the bath**).
* `QEnt.outDistQ_of_jfactor` (**the decoded distribution on a bath-entangled input**).
* `QEnt.statDist_ff_ent` (**Theorem 15.5 with feed-forward on bath-entangled encoded inputs**):
  within `2 ε (1 + ε)` of the adaptive Born law on `∑ₖ |ψₖ⟩⟨ψₖ|`,
  `ε = (1 + p_th (q₀ / p_th) ^ (2 ^ L)) ^ T - 1`, `p_th = 1 / 10484640`.
* `QEnt.statDist_ff_ent_of_near` (**any initial state**): `+ η (2 + η) / 2` for a state within
  `η` of `Enc_L(ℂ^Q) ⊗ H`.
* `QEnt.exists_level_polylog_statDist_ff_ent` (**with the overhead**).

## Restrictions, and what remains

* As in `QFF`: isometric noise with outcome-independent ideal bath dynamics, a noiseless
  controller, the Steane code with the constant `10484640`.
* The encoding `Enc_L` is still noiseless: the input is a state of the code space (or within `η`
  of it). **In-tower injection** (`MInj.jlevel`: raw states as physical qubits, noisy injection
  encoders at every level) is not covered. Its injected states are not within a small `η` of the
  code space (every encoder fault is an `O(q)` amplitude per magic state, and there are many), so
  it needs Lemma 15.7 in operator form for fault paths whose level-`0` image is a nonempty set of
  first waits on the register: (a) the Pauli-branch reduction of `MInj.bornLawI_inj` iterated
  over `MInj.jlevel` with decoded records; (b) the logical frame lift through the injection
  prefixes (`MInj.enc_back`) avoiding the bad rectangles; (c) covariance for Pauli frames on the
  bad leaves inserted *after* their first wait, which is what would give the decoded Gram form
  `∑_{P, P'} J_{P P'}(h, h') ⟨P ψ, E_r P' ψ'⟩` (Paulis `P` on the bad leaves); (d) the level
  reduction with the non-uniform rate `O(q)` on the register first waits. Steps 2-4 above are
  the parts of that argument that do not depend on the injection prefixes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, eqs. (15.34)-(15.38), (15.67), (15.97)-(15.104)),
Sections 13.2 and 13.4 (magic states, non-fault-tolerant injection), Section 14.7.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QEnt

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QFF

/-! ### The fault-path operators as uniform superpositions of fault runs -/

section Expand

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A uniform expansion into fault runs**: the operator `T`, applied to `ξ ⊗ h`, is
`∑ᵢ runF ξ P (M i) ⊗ B i h` for finitely many location operators `M i ∈ S` and bath operators
`B i`, **the same for every input `ξ` and every bath vector `h`**. -/
def UExp (D : STower.Circuit Out) (S : Set (D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ))
    (P : List (D.L × Op D.Q)) (T : (Cfg D.L D.Q → ℂ) → H → StateSp (Cfg D.L D.Q) H) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (M : ι → D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (B : ι → H →L[ℂ] H), (∀ i, M i ∈ S) ∧ ∀ ξ h, T ξ h = ∑ i, tensV (runF ξ P (M i)) (B i h)

theorem uexp_ideal {D : STower.Circuit Out} {Φ : Finset D.L} {P : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (hxp : x ∈ D.prog) (hxΦ : x.1 ∉ Φ) (A : H →L[ℂ] H)
    {T : (Cfg D.L D.Q → ℂ) → H → StateSp (Cfg D.L D.Q) H} (hT : UExp D (Frames D Φ) P T) :
    UExp D (Frames D Φ) (P ++ [x])
      (fun ξ h => slotOp x.1 (idealK D x) (fun _ => A) (T ξ h)) := by
  obtain ⟨ι, _, M, B, hM, hT⟩ := hT
  refine ⟨ι, inferInstance, M, fun i => A.comp (B i), hM, fun ξ h => ?_⟩
  dsimp only
  rw [hT, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [slotOp_tensV_const, runF_snoc, (hM i x hxp).1 hxΦ]
  rfl

theorem uexp_fault {D : STower.Circuit Out} {Φ : Finset D.L} {P : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (hxp : x ∈ D.prog) (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ) {n : ℕ}
    (M₁ : Fin n → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (hM₁ : ∀ j b, IsLocalMat (opSupp x.2) (M₁ j b)) (E : Fin n → Bool → H →L[ℂ] H)
    {T : (Cfg D.L D.Q → ℂ) → H → StateSp (Cfg D.L D.Q) H} (hT : UExp D (Frames D Φ) P T) :
    UExp D (Frames D Φ) (P ++ [x])
      (fun ξ h => (∑ j, slotOp x.1 (M₁ j) (E j) : CoherentTower.Op (Cfg D.L D.Q) H) (T ξ h)) := by
  obtain ⟨ι, _, M, B, hM, hT⟩ := hT
  set M' : ι × Fin n × Bool → D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
    fun a => Function.update (M a.1) x.1 (fun b => if b = a.2.2 then M₁ a.2.1 b else 0) with hM'
  refine ⟨ι × Fin n × Bool, inferInstance, M', fun a => (E a.2.1 a.2.2).comp (B a.1),
    fun a y hy => ⟨fun hyΦ => ?_, fun hyΦ b => ?_⟩, fun ξ h => ?_⟩
  · have hne : y.1 ≠ x.1 := fun h => hyΦ (h ▸ hxΦ)
    simp only [hM', Function.update_of_ne hne]
    exact (hM a.1 y hy).1 hyΦ
  · by_cases hyx : y.1 = x.1
    · have hyx' : y = x := List.inj_on_of_nodup_map D.nodup hy hxp hyx
      subst hyx'
      simp only [hM', Function.update_self]
      split_ifs
      · exact hM₁ _ b
      · exact isLocalMat_zero _
    · simp only [hM', Function.update_of_ne hyx]
      exact (hM a.1 y hy).2 hyΦ b
  · dsimp only
    rw [hT, FunLike.coe_sum, Finset.sum_apply]
    simp only [map_sum, slotOp_tensV]
    conv_rhs => rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
    congr 1
    rw [runF_snoc]
    simp only [hM', Function.update_self]
    rw [runF_congr (M' := M i) fun z hz => Function.update_of_ne (ne_of_not_mem_fst hx hz) _ _]

theorem UExp.mono {D : STower.Circuit Out}
    {S S' : Set (D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)} (hS : S ⊆ S')
    {P : List (D.L × Op D.Q)}
    {T : (Cfg D.L D.Q → ℂ) → H → StateSp (Cfg D.L D.Q) H} (hT : UExp D S P T) :
    UExp D S' P T := by
  obtain ⟨ι, _, M, B, hM, hT⟩ := hT
  exact ⟨ι, inferInstance, M, B, fun i => hS (hM i), hT⟩

theorem uexp_zero (D : STower.Circuit Out)
    (S : Set (D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)) (P : List (D.L × Op D.Q)) :
    UExp (H := H) D S P (fun _ _ => 0) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun _ _ => by simp⟩

theorem UExp.add {D : STower.Circuit Out}
    {S : Set (D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)} {P : List (D.L × Op D.Q)}
    {T T' : (Cfg D.L D.Q → ℂ) → H → StateSp (Cfg D.L D.Q) H} (hT : UExp D S P T)
    (hT' : UExp D S P T') : UExp D S P (fun ξ h => T ξ h + T' ξ h) := by
  obtain ⟨ι, _, M, B, hM, hT⟩ := hT
  obtain ⟨ι', _, M', B', hM', hT'⟩ := hT'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim M M', Sum.elim B B', fun i => ?_, fun ξ h => ?_⟩
  · cases i with
    | inl i => exact hM i
    | inr i => exact hM' i
  · change T ξ h + T' ξ h = _
    rw [hT, hT', Fintype.sum_sum_type]
    rfl

theorem uexp_sum {D : STower.Circuit Out}
    {S : Set (D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)} {P : List (D.L × Op D.Q)}
    {κ : Type*} (s : Finset κ) {T : κ → (Cfg D.L D.Q → ℂ) → H → StateSp (Cfg D.L D.Q) H}
    (hT : ∀ k ∈ s, UExp D S P (T k)) : UExp D S P (fun ξ h => ∑ k ∈ s, T k ξ h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uexp_zero D S P
  | insert k s hk ih =>
    have h := (hT k (mem_insert_self k s)).add (ih fun j hj => hT j (mem_insert_of_mem hj))
    simpa only [sum_insert hk] using h

/-- A uniform expansion indexed by `Fin n`. -/
theorem UExp.toFin {D : STower.Circuit Out}
    {S : Set (D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)} {P : List (D.L × Op D.Q)}
    {T : (Cfg D.L D.Q → ℂ) → H → StateSp (Cfg D.L D.Q) H} (hT : UExp D S P T) :
    ∃ (n : ℕ) (M : Fin n → D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
      (B : Fin n → H →L[ℂ] H), (∀ i, M i ∈ S) ∧
        ∀ ξ h, T ξ h = ∑ i, tensV (runF ξ P (M i)) (B i h) := by
  obtain ⟨ι, _, M, B, hM, hT⟩ := hT
  set e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => B (e.symm i), fun i => hM _,
    fun ξ h => ?_⟩
  rw [hT]
  exact (Equiv.sum_comp e.symm (fun i => tensV (runF ξ P (M i)) (B i h))).symm

/-- **Lemma 15.6 in operator form, uniformly in the input** (prefix form): the product of the
location operators of a fault path is a uniform superposition of fault runs on the path. -/
theorem uexp_prod {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) (hB : N.BathIndep)
    (Φ : Finset D.L) :
    ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      UExp D (Frames D Φ) P (fun ξ h =>
        (P.map fun x => Φ.piecewise (fun l => N.V l - N.G l) N.G x.1).reverse.prod
          (tensV ξ h)) := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨Unit, inferInstance, fun _ => idealM D, fun _ => ContinuousLinearMap.id ℂ H,
      fun _ => idealM_mem_frames D Φ, fun ξ h => ?_⟩
    simp [runF]
  | append_singleton P x ih =>
    intro hnd hsub
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    have hxp : x ∈ D.prog := hsub x (List.mem_append_right _ (List.mem_singleton_self _))
    have ih' := ih hnd' fun y hy => hsub y (List.mem_append_left _ hy)
    have e : ∀ ξ h, ((P ++ [x]).map fun x =>
          Φ.piecewise (fun l => N.V l - N.G l) N.G x.1).reverse.prod (tensV ξ h) =
          Φ.piecewise (fun l => N.V l - N.G l) N.G x.1 ((P.map fun x =>
            Φ.piecewise (fun l => N.V l - N.G l) N.G x.1).reverse.prod (tensV ξ h)) :=
        fun ξ h => by
      rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
        List.singleton_append, List.prod_cons, mul_apply_eq_comp]
    simp only [e]
    by_cases hxΦ : x.1 ∈ Φ
    · rw [Finset.piecewise_eq_of_mem _ _ _ hxΦ]
      obtain ⟨n, M, E, hM, hME⟩ := N.local_fault x hxp
      rw [hME]
      exact uexp_fault hxp hx hxΦ M hM E ih'
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hxΦ]
      obtain ⟨A, hA⟩ := hB x hxp
      rw [hA]
      exact uexp_ideal hxp hxΦ A ih'

/-- **A fault-path operator is a uniform superposition of fault runs on its path.** -/
theorem uexp_pathOp {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) (hB : N.BathIndep)
    (Φ : Finset D.L) :
    UExp D (Frames D Φ) D.prog (fun ξ h => N.pathOp Φ (tensV ξ h)) := by
  have h := uexp_prod N hB Φ D.prog D.nodup fun _ h => h
  simp only [QNoise.pathOp, evolS_apply]
  exact h

/-- **A sum of fault-path operators is a uniform superposition of fault runs** on its paths. -/
theorem uexp_sum_pathOp {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) (hB : N.BathIndep)
    (s : Finset (Finset D.L)) :
    UExp D {M | ∃ Φ ∈ s, M ∈ Frames D Φ} D.prog
      (fun ξ h => (∑ Φ ∈ s, N.pathOp Φ : CoherentTower.Op (Cfg D.L D.Q) H) (tensV ξ h)) := by
  have h := uexp_sum (H := H) (S := {M | ∃ Φ ∈ s, M ∈ Frames D Φ}) (P := D.prog) s
    (T := fun Φ ξ h => N.pathOp Φ (tensV ξ h))
    fun Φ hΦ => (uexp_pathOp N hB Φ).mono fun M hM => (⟨Φ, hΦ, hM⟩ : ∃ Φ ∈ s, M ∈ Frames D Φ)
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact h

end Expand

/-! ### The decoded Gram form of states with a bath -/

section GramH

variable {X : Type} [Fintype X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {R : Type} [DecidableEq R]

/-- **The decoded Gram form of two states of computer and bath** on the outcome `o`:
`∑_{p ↦ o} ⟨Ψ p, Ψ' p⟩`. -/
noncomputable def gramH (f : X → R) (Ψ Ψ' : StateSp X H) (o : R) : ℂ :=
  ∑ p with f p = o, inner ℂ (Ψ p) (Ψ' p)

theorem outDistQ_eq_gramH (f : X → R) (Ψ : StateSp X H) (o : R) :
    ((outDistQ f Ψ o : ℝ) : ℂ) = gramH f Ψ Ψ o := by
  unfold outDistQ gramH
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem gramH_sum_left {ι : Type*} (s : Finset ι) (f : X → R) (Ψ : ι → StateSp X H)
    (Ψ' : StateSp X H) (o : R) :
    gramH f (∑ i ∈ s, Ψ i) Ψ' o = ∑ i ∈ s, gramH f (Ψ i) Ψ' o := by
  unfold gramH
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_apply_X, sum_inner]

theorem gramH_sum_right {ι : Type*} (s : Finset ι) (f : X → R) (Ψ : StateSp X H)
    (Ψ' : ι → StateSp X H) (o : R) :
    gramH f Ψ (∑ i ∈ s, Ψ' i) o = ∑ i ∈ s, gramH f Ψ (Ψ' i) o := by
  unfold gramH
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_apply_X, inner_sum]

theorem gramH_tensV (f : X → R) (ξ ξ' : X → ℂ) (h h' : H) (o : R) :
    gramH f (tensV ξ h) (tensV ξ' h') o = inner ℂ h h' * gramQ f ξ ξ' o := by
  unfold gramH gramQ
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [tensV_apply, tensV_apply, inner_smul_left, inner_smul_right]
  simp only [Complex.star_def]
  ring

theorem sum_gramH [Fintype R] (f : X → R) (Ψ Ψ' : StateSp X H) :
    ∑ o, gramH f Ψ Ψ' o = inner ℂ Ψ Ψ' := by
  unfold gramH
  rw [sum_fiberwise univ f fun p => inner ℂ (Ψ p) (Ψ' p), PiLp.inner_apply]

end GramH

/-! ### The junk form -/

section Junk

/-- **A sesquilinear form on the bath**, through its values on finite combinations. -/
def Sesq {H : Type*} [AddCommGroup H] [Module ℂ H] (J : H → H → ℂ) : Prop :=
  ∀ (n : ℕ) (c d : Fin n → ℂ) (h : Fin n → H),
    J (∑ k, c k • h k) (∑ k, d k • h k) = ∑ k, ∑ k', star (c k) * d k' * J (h k) (h k')

theorem inner_sum_smul_sum_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (d : κ → ℂ) (u : ι → H) (w : κ → H) :
    inner ℂ (∑ k, c k • u k) (∑ k', d k' • w k') =
      ∑ k, ∑ k', star (c k) * d k' * inner ℂ (u k) (w k') := by
  rw [sum_inner]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_sum, mul_sum]
  refine sum_congr rfl fun k' _ => ?_
  rw [inner_smul_right, Complex.star_def]
  ring

theorem sesq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Sesq (fun h h' : H => inner ℂ h h') :=
  fun _ c d h => inner_sum_smul_sum_smul c d h h

variable {Out : Type}

/-- `⟨ψ, E_r ψ'⟩ = ∑_{m ↦ r} ⟨K_m ψ, K_m ψ'⟩`. -/
theorem dot_gE_eq (C : STower.Circuit Out) (ψ ψ' : (C.Q → F2) → ℂ) (r : C.L → Bool) :
    star ψ ⬝ᵥ (gE C r *ᵥ ψ') = ∑ m, if C.qrecord 0 m = r then
      ∑ x, star ((C.krausOf 0 m *ᵥ ψ) x) * (C.krausOf 0 m *ᵥ ψ') x else 0 := by
  unfold gE
  rw [Matrix.sum_mulVec univ, dotProduct_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [← mulVec_mulVec, ← star_mulVec_dot]
    rfl
  · simp

/-- **The junk identity**: a sesquilinear form `J` on the bath, weighting the ideal Gram
matrices of a bath-entangled input `∑ₖ ψₖ ⊗ hₖ`, gives `∑_{m ↦ r} ∑_x J(vₘₓ, vₘₓ)`,
`vₘₓ = ∑ₖ (Kₘ ψₖ)(x) hₖ` the bath vector of the branch `m` at the configuration `x`. -/
theorem sum_J_gE {H : Type*} [AddCommGroup H] [Module ℂ H] {J : H → H → ℂ} (hJ : Sesq J)
    (C : STower.Circuit Out) {n : ℕ} (ψ : Fin n → (C.Q → F2) → ℂ) (h : Fin n → H)
    (r : C.L → Bool) :
    ∑ k, ∑ k', J (h k) (h k') * (star (ψ k) ⬝ᵥ (gE C r *ᵥ ψ k')) =
      ∑ m, if C.qrecord 0 m = r then
        ∑ x, J (∑ k, (C.krausOf 0 m *ᵥ ψ k) x • h k) (∑ k, (C.krausOf 0 m *ᵥ ψ k) x • h k)
        else 0 := by
  have hR : ∀ m x, J (∑ k, (C.krausOf 0 m *ᵥ ψ k) x • h k) (∑ k, (C.krausOf 0 m *ᵥ ψ k) x • h k) =
      ∑ k, ∑ k', star ((C.krausOf 0 m *ᵥ ψ k) x) * (C.krausOf 0 m *ᵥ ψ k') x * J (h k) (h k') :=
    fun m x => hJ n _ _ h
  simp only [dot_gE_eq, mul_sum]
  conv_lhs => enter [2, k]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · simp only [hR, mul_sum]
    conv_rhs => rw [sum_comm]; enter [2, k]; rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => sum_congr rfl fun x _ => ?_
    ring
  · simp

end Junk

/-! ### The good part of the input tower on bath-entangled encoded inputs -/

section Tower

variable {Out' : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Lemma 15.7 in operator form with the bath** (from `QIn.gram_runsI`): the decoded Gram form
of the good part of the level-`L` input tower on two encoded inputs with bath vectors is a
sesquilinear form `J` of the bath vectors (independent of the inputs and the record) times the
ideal one. The good part acts on the logical input as the ideal circuit, and on the bath through
an input-independent junk form. -/
theorem gramH_goodI (S : STower.Circuit Out') (L : ℕ) {q : ℝ} (N : QNoise (towerI S L) H q)
    (hB : N.BathIndep) :
    ∃ J : H → H → ℂ, Sesq J ∧ ∀ (ψ ψ' : (S.Q → F2) → ℂ) (h h' : H) (r : S.L → Bool),
      gramH (recI S L) (goodI S L N (vec 0 (encVI S L ψ) h))
        (goodI S L N (vec 0 (encVI S L ψ') h')) r = J h h' * (star ψ ⬝ᵥ (gE S r *ᵥ ψ')) := by
  obtain ⟨n, M, B, hM, hexp⟩ := (uexp_sum_pathOp N hB
    (univ.filter fun Φ => cbadI S L Φ = ∅)).toFin
  have hκ : ∀ i j, ∃ κ : ℂ, ∀ (ψ ψ' : (S.Q → F2) → ℂ) (r : S.L → Bool),
      gramQ (recI S L) (runI S L (M i) ψ) (runI S L (M j) ψ') r =
        κ * (star ψ ⬝ᵥ (gE S r *ᵥ ψ')) := by
    intro i j
    obtain ⟨Φ, hΦ, hMi⟩ := hM i
    obtain ⟨Φ', hΦ', hMj⟩ := hM j
    exact gram_runsI (mem_filter.mp hΦ).2 (mem_filter.mp hΦ').2 hMi hMj
  choose κ hκ using hκ
  refine ⟨fun h h' => ∑ i, ∑ j, κ i j * inner ℂ (B i h) (B j h'), fun m c d h => ?_,
    fun ψ ψ' h h' r => ?_⟩
  · simp only [map_sum, map_smul, inner_sum_smul_sum_smul, mul_sum]
    conv_lhs => enter [2, i]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    conv_lhs => enter [2, j]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k' _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · have e : ∀ ξ h, goodI S L N (tensV ξ h) = ∑ i, tensV (runF ξ (towerI S L).prog (M i)) (B i h) :=
      fun ξ h => by rw [← hexp]; rfl
    rw [vec_eq_tensV, vec_eq_tensV, e, e, gramH_sum_left]
    simp only [gramH_sum_right, gramH_tensV]
    simp only [sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show runF (cfgOf (encVI S L ψ)) (towerI S L).prog (M i) = runI S L (M i) ψ from rfl,
      show runF (cfgOf (encVI S L ψ')) (towerI S L).prog (M j) = runI S L (M j) ψ' from rfl,
      hκ]
    ring

/-- **Lemma 15.7 with the bath, as a property of a circuit**: the good part of every
outcome-independent coherent noise on `D` (the fault paths whose image under `bad` is empty),
on encoded inputs `enc ψ ⊗ h` read by `rec`, has decoded Gram form `J(h, h') ⟨ψ, E_r ψ'⟩`, `E_r`
the ideal Gram matrices of `S`, for a sesquilinear junk form `J`. -/
def JFactorAt (D : STower.Circuit Out') (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : ℝ) {X : Type} [DecidableEq X] (bad : Finset D.L → Finset X)
    {Out'' : Type} (S : STower.Circuit Out'') (enc : ((S.Q → F2) → ℂ) → (D.Q → F2) → ℂ)
    (rec : Cfg D.L D.Q → S.L → Bool) : Prop :=
  ∀ N : QNoise D H q, N.BathIndep → ∃ J : H → H → ℂ, Sesq J ∧
    ∀ (ψ ψ' : (S.Q → F2) → ℂ) (h h' : H) (r : S.L → Bool),
      gramH rec ((∑ Φ with bad Φ = ∅, N.pathOp Φ) (vec 0 (enc ψ) h))
        ((∑ Φ with bad Φ = ∅, N.pathOp Φ) (vec 0 (enc ψ') h')) r =
        J h h' * (star ψ ⬝ᵥ (gE S r *ᵥ ψ'))

theorem JFactorAt.of_eq {D D' : STower.Circuit Out'} (e : D = D') {q : ℝ} {X : Type}
    [DecidableEq X] {bad : Finset D.L → Finset X} {bad' : Finset D'.L → Finset X}
    {Out'' : Type} {S : STower.Circuit Out''} {enc : ((S.Q → F2) → ℂ) → (D.Q → F2) → ℂ}
    {enc' : ((S.Q → F2) → ℂ) → (D'.Q → F2) → ℂ} {rec : Cfg D.L D.Q → S.L → Bool}
    {rec' : Cfg D'.L D'.Q → S.L → Bool} (h1 : HEq bad bad') (h2 : HEq enc enc')
    (h3 : HEq rec rec') (h : JFactorAt D' H q bad' S enc' rec') :
    JFactorAt D H q bad S enc rec := by
  subst e
  cases h1
  cases h2
  cases h3
  exact h

theorem jfactorAt_towerI (S : STower.Circuit Out') (L : ℕ) (q : ℝ) :
    JFactorAt (towerI S L) H q (cbadI S L) S (encVI S L) (recI S L) :=
  fun N hB => gramH_goodI S L N hB

end Tower

/-! ### From the junk form to the outcome distribution -/

section Dist

variable {Out₁ Out₂ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `∑_r ⟨e, E_r e⟩ = 1` for a unit vector `e`. -/
theorem sum_dot_gE (S : STower.Circuit Out₂) {e : (S.Q → F2) → ℂ} (he : ∑ y, ‖e y‖ ^ 2 = 1) :
    ∑ r, star e ⬝ᵥ (gE S r *ᵥ e) = 1 := by
  simp only [dot_gE]
  rw [← Complex.ofReal_sum, sum_recDistI_eq_one S (isDensity_pure he) 0, Complex.ofReal_one]

/-- **The decoded distribution of a good part with a junk form on a bath-entangled encoded
input**: if the decoded Gram form of `G` on encoded inputs with bath vectors is
`J(h, h') ⟨ψ, E_r ψ'⟩`, then on `∑ₖ enc ψₖ ⊗ hₖ` the probability of the record `r` is
`∑_{m ↦ r} ∑_x ‖G (enc e ⊗ vₘₓ)‖²`, `vₘₓ = ∑ₖ (Kₘ ψₖ)(x) hₖ` and `e` any unit vector: the
ideal branches of `S`, the bath norm replaced by the junk norm `‖G (enc e ⊗ ·)‖`. -/
theorem outDistQ_of_jfactor {D : STower.Circuit Out₁} {S : STower.Circuit Out₂}
    {G : CoherentTower.Op (Cfg D.L D.Q) H} {enc : ((S.Q → F2) → ℂ) → (D.Q → F2) → ℂ}
    {rec : Cfg D.L D.Q → S.L → Bool} {J : H → H → ℂ} (hJ : Sesq J)
    (hgram : ∀ (ψ ψ' : (S.Q → F2) → ℂ) (h h' : H) (r : S.L → Bool),
      gramH rec (G (vec 0 (enc ψ) h)) (G (vec 0 (enc ψ') h')) r =
        J h h' * (star ψ ⬝ᵥ (gE S r *ᵥ ψ')))
    {e : (S.Q → F2) → ℂ} (he : ∑ y, ‖e y‖ ^ 2 = 1) {n : ℕ} (ψ : Fin n → (S.Q → F2) → ℂ)
    (h : Fin n → H) (r : S.L → Bool) :
    outDistQ rec (G (∑ k, vec 0 (enc (ψ k)) (h k))) r =
      ∑ m, if S.qrecord 0 m = r then
        ∑ x, ‖G (vec 0 (enc e) (∑ k, (S.krausOf 0 m *ᵥ ψ k) x • h k))‖ ^ 2 else 0 := by
  have hJn : ∀ w, J w w = ((‖G (vec 0 (enc e) w)‖ ^ 2 : ℝ) : ℂ) := by
    intro w
    have h1 := sum_gramH rec (G (vec 0 (enc e) w)) (G (vec 0 (enc e) w))
    simp only [hgram, ← mul_sum, sum_dot_gE S he, mul_one] at h1
    rw [h1, inner_self_eq_norm_sq_to_K]
    norm_cast
  apply Complex.ofReal_injective
  rw [outDistQ_eq_gramH, map_sum, gramH_sum_left]
  simp only [gramH_sum_right, hgram]
  rw [sum_J_gE hJ]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [hJn]
    push_cast
    rfl
  · rfl

/-- The Born probability is linear in the input density matrix. -/
theorem recDistI_sum (C : STower.Circuit Out₂) {ι : Type*} (s : Finset ι)
    (ρ : ι → Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (∑ k ∈ s, ρ k) F r = ∑ k ∈ s, recDistI C (ρ k) F r := by
  unfold recDistI
  simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

/-- **The ideal side**: on the mixed input `∑ₖ |ψₖ⟩⟨ψₖ|`, the reduced state of `∑ₖ ψₖ ⊗ eₖ` for an
orthonormal family `eₖ`, the probability of the record `r` is `∑_{m ↦ r} ∑_x ‖vₘₓ‖²`. -/
theorem recDistI_mix (C : STower.Circuit Out₂) {n : ℕ} (ψ : Fin n → (C.Q → F2) → ℂ)
    {e : Fin n → H} (he : Orthonormal ℂ e) (r : C.L → Bool) :
    recDistI C (∑ k, vecMulVec (ψ k) (star (ψ k))) 0 r =
      ∑ m, if C.qrecord 0 m = r then
        ∑ x, ‖∑ k, (C.krausOf 0 m *ᵥ ψ k) x • e k‖ ^ 2 else 0 := by
  apply Complex.ofReal_injective
  rw [recDistI_sum]
  push_cast
  simp only [← dot_gE]
  have h1 := sum_J_gE (sesq_inner (H := H)) C ψ e r
  have h2 : ∑ k, ∑ k', inner ℂ (e k) (e k') * (star (ψ k) ⬝ᵥ (gE C r *ᵥ ψ k')) =
      ∑ k, star (ψ k) ⬝ᵥ (gE C r *ᵥ ψ k) := by
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single k]
    · rw [(orthonormal_iff_ite.mp he) k k, ite_eq_left rfl, one_mul]
    · intro k' _ hk'
      rw [(orthonormal_iff_ite.mp he) k k', ite_eq_right (Ne.symm hk'), zero_mul]
    · simp
  rw [← h2, h1]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  · rfl

end Dist

/-! ### The levels of the feed-forward tower on bath-entangled encoded inputs -/

section Levels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Out : Type} (A : FCircuit Out) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)

theorem encN_heq_fun (κ : A.C.L → Bool) (L : ℕ) : HEq (encN A ρ L) (encVI (base A κ) L) :=
  Function.hfunext rfl fun ψ ψ' h => by
    obtain rfl := eq_of_heq h
    exact encN_heq A ρ κ ψ L

/-- **Lemma 15.7 with the bath on the slices of the feed-forward tower.** -/
theorem jfactorAt_slice (L : ℕ) (q : ℝ) (κ : A.C.L → Bool) :
    JFactorAt ((ilevel A ρ L).slice κ) H q (cbadN A ρ L) (base A κ) (encN A ρ L)
      (recN A ρ κ L) :=
  JFactorAt.of_eq (slice_eq_towerI A ρ κ L) (cbadN_heq A ρ κ L) (encN_heq_fun A ρ κ L)
    (recN_heq A ρ κ L) (jfactorAt_towerI (base A κ) L q)

theorem encN_smul (c : ℂ) (φ : (A.C.Q → F2) → ℂ) : ∀ L, encN A ρ L (c • φ) = c • encN A ρ L φ
  | 0 => rfl
  | L + 1 => by
    change encM _ *ᵥ encN A ρ L (c • φ) = c • (encM _ *ᵥ encN A ρ L φ)
    rw [encN_smul c φ L, mulVec_smul]

/-- **The encoding is isometric.** -/
theorem sum_norm_encN_eq (φ : (A.C.Q → F2) → ℂ) (L : ℕ) :
    ∑ y, ‖encN A ρ L φ y‖ ^ 2 = ∑ y, ‖φ y‖ ^ 2 := by
  set s := ∑ y, ‖φ y‖ ^ 2 with hs_def
  have hs0 : 0 ≤ s := sum_nonneg fun _ _ => by positivity
  rcases hs0.lt_or_eq with hs | hs
  · set c : ℂ := (((Real.sqrt s)⁻¹ : ℝ) : ℂ) with hc
    have hcn : ‖c‖ ^ 2 = s⁻¹ := by
      rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le]
    have hu : ∑ y, ‖(c • φ) y‖ ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, hcn]
      rw [← hs_def, inv_mul_cancel₀ hs.ne']
    have h := sum_norm_encN A ρ hu L
    rw [encN_smul] at h
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, hcn] at h
    field_simp at h
    exact h
  · have hφ : φ = (0 : ℂ) • φ := by
      funext y
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hs.symm y (mem_univ _)
      simp only [Pi.smul_apply, zero_smul]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    rw [← hs, hφ, encN_smul, zero_smul]
    simp

theorem inner_vec_zero {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (φ φ' : (Q → F2) → ℂ) (h h' : H) :
    inner ℂ (vec (0 : L → Bool) φ h) (vec 0 φ' h') = inner ℂ h h' * ∑ y, star (φ y) * φ' y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sum_eq_single (0 : L → Bool)]
  · rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [vec_apply, ite_true, inner_smul_left, inner_smul_right, Complex.star_def]
    ring
  · intro s _ hs
    exact sum_eq_zero fun y _ => by simp [vec_apply, hs]
  · simp

/-- **The norm of a bath-entangled encoded input** `∑ₖ Enc ψₖ ⊗ eₖ`, `eₖ` orthonormal. -/
theorem norm_sq_sum_vec {n : ℕ} (ψ : Fin n → (A.C.Q → F2) → ℂ) {e : Fin n → H}
    (he : Orthonormal ℂ e) (L : ℕ) :
    ‖∑ k, vec (0 : (ilevel A ρ L).B.L → Bool) (encN A ρ L (ψ k)) (e k)‖ ^ 2 =
      ∑ k, ∑ y, ‖ψ k y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  suffices hc : inner ℂ (∑ k, vec (0 : (ilevel A ρ L).B.L → Bool) (encN A ρ L (ψ k)) (e k))
      (∑ k, vec (0 : (ilevel A ρ L).B.L → Bool) (encN A ρ L (ψ k)) (e k)) =
      ((∑ k, ∑ y, ‖ψ k y‖ ^ 2 : ℝ) : ℂ) by
    rw [hc]
    exact Complex.ofReal_re _
  rw [sum_inner]
  simp only [inner_sum, inner_vec_zero]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single k]
  · rw [(orthonormal_iff_ite.mp he) k k, ite_eq_left rfl, one_mul]
    have h := congrArg (fun t : ℝ => (t : ℂ)) (sum_norm_encN_eq A ρ (ψ k) L)
    push_cast at h
    rw [← h]
    refine sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  · intro k' _ hk'
    rw [(orthonormal_iff_ite.mp he) k k', ite_eq_right (Ne.symm hk'), zero_mul]
  · simp

/-- **The reduced logical state** of `∑ₖ Enc ψₖ ⊗ eₖ`, `eₖ` orthonormal, is a density matrix. -/
theorem isDensity_mix {n : ℕ} (ψ : Fin n → (A.C.Q → F2) → ℂ) (hψ : ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1) :
    IsDensity (∑ k, vecMulVec (ψ k) (star (ψ k))) where
  psd := posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star (ψ k)
  trace_eq := by
    rw [trace_sum]
    simp only [trace_vecMulVec]
    have e : ∀ k, ψ k ⬝ᵥ star (ψ k) = ((∑ y, ‖ψ k y‖ ^ 2 : ℝ) : ℂ) := fun k => by
      push_cast
      refine sum_congr rfl fun y _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.mul_conj']
    simp only [e]
    rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]

end Levels

/-! ### Theorem 15.5 with feed-forward on bath-entangled encoded inputs -/

section FF

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `|a² - b²| ≤ ε (2 + ε) b²` when `|a - b| ≤ ε b`. -/
theorem abs_sq_sub_sq_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (h : |a - b| ≤ ε * b) : |a ^ 2 - b ^ 2| ≤ ε * (2 + ε) * b ^ 2 := by
  have e : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  have h1 : a + b ≤ (2 + ε) * b := by
    have := le_abs_self (a - b)
    nlinarith
  rw [e, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  calc |a - b| * (a + b) ≤ (ε * b) * ((2 + ε) * b) :=
        mul_le_mul h h1 (add_nonneg ha hb) (by positivity)
    _ = ε * (2 + ε) * b ^ 2 := by ring

theorem sum_norm_bv {X : Type} [Fintype X] [DecidableEq X] (y₀ : X) :
    ∑ y, ‖bv y₀ y‖ ^ 2 = 1 := by
  rw [sum_eq_single y₀]
  · simp [bv]
  · intro y _ hy
    simp [bv, hy]
  · simp

variable [Nontrivial H] {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 with feed-forward on a bath-entangled encoded input**, with the input density
matrix named. -/
theorem statDist_ff_ent_aux (A : FCircuit Out) {n : ℕ} (ψ : Fin n → (A.C.Q → F2) → ℂ)
    (hψ : ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1) {e : Fin n → H} (he : Orthonormal ℂ e)
    {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : ρ = ∑ k, vecMulVec (ψ k) (star (ψ k)))
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : FFNoise (ilevel A ρ L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) :
    totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A ρ L).dec
        (regRec (ilevel A ρ L).B.prog p.1)))
        (N.evolution (∑ k, vec 0 (encN A ρ L (ψ k)) (e k))))
      (A.adaptLaw ρ) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) := by
  have hρd : IsDensity ρ := hρ ▸ isDensity_mix A ψ hψ
  have hg : IGood A (ilevel A ρ L) := igood_level hρd L
  set ε := (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1 with hεdef
  have hε0 : 0 ≤ ε := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L :=
      one_le_pow₀ (by linarith)
    linarith
  set v : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H :=
    ∑ k, vec 0 (encN A ρ L (ψ k)) (e k) with hvdef
  have hv1 : ‖v‖ = 1 := by
    have h := norm_sq_sum_vec A ρ ψ he L
    rw [hψ] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)
  have hvc : ClearOff (fun _ => False) v := ClearOff.sum _ fun k _ => vec_zero_clearOff _ _
  have hbad := norm_sum_cbadN_ne_le A ρ L hq₀ hsmall hth
    (E := CoherentTower.Op (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H)
  -- the feed-forward evolution: good and bad part
  set Gf := ∑ Φ with cbadN A ρ L Φ = ∅, N.pathOp Φ v with hGf
  set Bf := ∑ Φ with cbadN A ρ L Φ ≠ ∅, N.pathOp Φ v with hBf
  have hev : N.evolution v = Gf + Bf := by
    rw [← (N.sum_pathOp_and_isLocallyBounded hg).1, _root_.sum_apply]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hn : ‖Gf + Bf‖ = 1 := by rw [← hev, N.norm_evolution hg hN hvc, hv1]
  have hb : ‖Bf‖ ≤ ε := by
    have e : Bf = (∑ Φ with cbadN A ρ L Φ ≠ ∅, N.pathOp Φ) v := by
      rw [hBf, _root_.sum_apply]
    rw [e]
    refine ((ContinuousLinearMap.le_opNorm _ v)).trans ?_
    rw [hv1, mul_one]
    exact hbad _ (N.sum_pathOp_and_isLocallyBounded hg).2
  have hG1 : ‖Gf‖ ≤ 1 + ε := by
    have h := norm_sub_le (Gf + Bf) Bf
    rw [add_sub_cancel_right, hn] at h
    linarith
  -- the branches
  set Gop : (A.C.L → Bool) → CoherentTower.Op (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H :=
    fun κ => ∑ Φ with cbadN A ρ L Φ = ∅, (N.N κ).pathOp Φ with hGop
  set e₀ : (A.C.Q → F2) → ℂ := bv 0 with he₀def
  have he₀ : ∑ y, ‖e₀ y‖ ^ 2 = 1 := sum_norm_bv 0
  -- the junk norm is within `ε` of the bath norm
  have hjunk : ∀ κ w, |‖Gop κ (vec 0 (encN A ρ L e₀) w)‖ ^ 2 - ‖w‖ ^ 2| ≤
      ε * (2 + ε) * ‖w‖ ^ 2 := by
    intro κ w
    set x : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H := vec 0 (encN A ρ L e₀) w
    have hx : ‖x‖ = ‖w‖ := by
      have h := norm_vec_zero (L := (ilevel A ρ L).B.L) (encN A ρ L e₀) w
      rw [sum_norm_encN_eq A ρ e₀ L, he₀, one_mul] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
    have hxc : ClearOff (fun _ => False) x := vec_zero_clearOff _ _
    have hevκ : (N.N κ).evolution x = Gop κ x +
        (∑ Φ with cbadN A ρ L Φ ≠ ∅, (N.N κ).pathOp Φ) x := by
      rw [← (N.N κ).sum_pathOp_and_isLocallyBounded.1, hGop, ← _root_.add_apply]
      congr 1
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    have hU : ‖(N.N κ).evolution x‖ = ‖x‖ := norm_evolution_of_clear _ (hN κ) hxc
    have hBx : ‖(∑ Φ with cbadN A ρ L Φ ≠ ∅, (N.N κ).pathOp Φ) x‖ ≤ ε * ‖x‖ :=
      ((ContinuousLinearMap.le_opNorm _ x)).trans (mul_le_mul_of_nonneg_right
        (hbad _ (N.N κ).sum_pathOp_and_isLocallyBounded.2) (norm_nonneg _))
    have h1 : |‖Gop κ x‖ - ‖x‖| ≤ ε * ‖x‖ := by
      have h := abs_norm_sub_norm_le ((N.N κ).evolution x) (Gop κ x)
      rw [hevκ, add_sub_cancel_left, ← hevκ, hU, abs_sub_comm] at h
      exact h.trans hBx
    rw [hx] at h1
    exact abs_sq_sub_sq_le (norm_nonneg _) (norm_nonneg _) hε0 h1
  -- the decoded distribution of each branch is the ideal one with the junk norm
  have hcmp : ∀ κ r, |outDistQ (recN A ρ κ L) (Gop κ v) r - recDistI (base A κ) ρ 0 r| ≤
      ε * (2 + ε) * recDistI (base A κ) ρ 0 r := by
    intro κ r
    obtain ⟨J, hJ, hgram⟩ := jfactorAt_slice (H := H) A ρ L q₀ κ (N.N κ) (hB κ)
    have hPκ : recDistI (base A κ) ρ 0 r = ∑ m, if (base A κ).qrecord 0 m = r then
        ∑ x, ‖∑ k, ((base A κ).krausOf 0 m *ᵥ ψ k) x • e k‖ ^ 2 else 0 := by
      rw [hρ]
      exact recDistI_mix (base A κ) ψ he r
    rw [hvdef, outDistQ_of_jfactor hJ hgram he₀ ψ e r, hPκ, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    split_ifs
    · rw [← sum_sub_distrib, mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hjunk κ _)
    · simp
  -- causality: the good part of the feed-forward evolution is that of the decoded branch
  have hcaus : ∀ p, Gf p = Gop ((ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)) v p := by
    intro p
    rw [hGf, hGop, QCoh.sum_apply', _root_.sum_apply, QCoh.sum_apply']
    exact sum_congr rfl fun Φ _ => N.pathOp_apply hg Φ v p
  set P : (A.C.L → Bool) → ℝ := fun r => recDistI (base A r) ρ 0 r with hP
  have hrec : ∀ r, outDistQ (fun p => (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)) Gf r =
      outDistQ (recN A ρ r L) (Gop r v) r := by
    intro r
    unfold outDistQ
    have e : ∀ p : Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q,
        (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1) = r ↔ recN A ρ r L p = r :=
      fun p => by
      rw [eq_comm, ← ILevel.roK_eq_iff hg]
      rfl
    rw [Finset.filter_congr fun p _ => e p]
    refine sum_congr rfl fun p hp => ?_
    rw [hcaus p, (e p).mpr (mem_filter.mp hp).2]
  -- the estimate
  have hPn : ∀ r, 0 ≤ P r := fun r => recDistI_nonneg (base A r) hρd.psd 0 r
  have hP1 : ∑ r, P r = 1 := sum_recDistI_slice A hρd
  have hadapt : ∀ x, A.adaptLaw ρ x = ∑ r, if A.C.readout r = x then P r else 0 := by
    intro x
    unfold FCircuit.adaptLaw
    simp only [hP, recDistI_slice]
  set f : Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q → A.C.L → Bool :=
    fun p => (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1) with hf
  have hGx : ∀ x, outDistQ (fun p => A.C.readout (f p)) Gf x =
      ∑ r, if A.C.readout r = x then outDistQ (recN A ρ r L) (Gop r v) r else 0 := by
    intro x
    rw [outDistQ_comp f A.C.readout Gf x]
    exact sum_congr rfl fun r _ => by rw [hrec r]
  have h1 := sum_abs_outDistQ_add_sub_le (fun p => A.C.readout (f p)) Gf Bf
  have h2 : ∑ x, |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x| ≤
      ε * (2 + ε) := by
    calc ∑ x, |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x|
          ≤ ∑ x, ∑ r, if A.C.readout r = x then ε * (2 + ε) * P r else 0 := by
          refine sum_le_sum fun x _ => ?_
          rw [hGx, hadapt, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
          split_ifs
          · exact hcmp r r
          · simp
      _ = ∑ r, ε * (2 + ε) * P r := by
          rw [sum_comm]
          exact sum_congr rfl fun r _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
      _ = ε * (2 + ε) := by rw [← Finset.mul_sum, hP1, mul_one]
  have hb' : ‖Bf‖ * (2 * ‖Gf‖ + ‖Bf‖) ≤ ε * (2 * (1 + ε) + ε) := by gcongr
  rw [hev]
  simp only [totalVariationDistance_eq_half_mul]
  calc 1 / 2 * ∑ x, |outDistQ (fun p => A.C.readout (f p)) (Gf + Bf) x - A.adaptLaw ρ x|
        ≤ 1 / 2 * ∑ x, (|outDistQ (fun p => A.C.readout (f p)) (Gf + Bf) x -
            outDistQ (fun p => A.C.readout (f p)) Gf x| +
          |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x|) := by
        gcongr with x
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (ε * (2 * (1 + ε) + ε) + ε * (2 + ε)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb'
    _ = 2 * ε * (1 + ε) := by ring


/-- **Theorem 15.5 with feed-forward on a bath-entangled encoded input** (Clifford + `T` by
injection of encoded magic states, under coherent noise). Let `A` be a Clifford circuit with
causal feed-forward and let computer and bath start in `∑ₖ |0⟩ ⊗ Enc_L ψₖ ⊗ eₖ`, `eₖ`
orthonormal bath vectors, `∑ₖ ‖ψₖ‖² = 1`: a logical input **entangled with the bath** that drives
the later noise, with reduced state `ρ = ∑ₖ |ψₖ⟩⟨ψₖ|`. Under coherent non-Markovian noise with
feed-forward (`QFF.FFNoise`, isometric, outcome-independent ideal bath dynamics, amplitude `q₀`
below the threshold), the outcome distribution is within `2 ε (1 + ε)` of the adaptive Born law
of `A` on `ρ`, `ε = (1 + p_L) ^ T - 1`, independently of the number of branches and of the
entanglement with the bath. -/
theorem statDist_ff_ent (A : FCircuit Out) {n : ℕ} (ψ : Fin n → (A.C.Q → F2) → ℂ)
    (hψ : ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1) {e : Fin n → H} (he : Orthonormal ℂ e) (L : ℕ) {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : FFNoise (ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) :
    totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (∑ k, vecMulVec (ψ k)
        (star (ψ k))) L).dec
        (regRec (ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.prog p.1)))
        (N.evolution (∑ k, vec 0 (encN A (∑ k, vecMulVec (ψ k) (star (ψ k))) L (ψ k)) (e k))))
      (A.adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k)))) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) :=
  statDist_ff_ent_aux A ψ hψ he rfl L hq₀ hsmall hth N hN hB

/-- **Theorem 15.5 with feed-forward on any initial state**: if the initial state `Ψ₀` of
computer and bath is within `η` of a bath-entangled encoded input `∑ₖ |0⟩ ⊗ Enc_L ψₖ ⊗ eₖ`
(every unit state is, with `η` its distance to `Enc_L(ℂ^Q) ⊗ H`), the outcome distribution is
within `2 ε (1 + ε) + η (2 + η) / 2` of the adaptive Born law of `A` on `∑ₖ |ψₖ⟩⟨ψₖ|`. -/
theorem statDist_ff_ent_of_near (A : FCircuit Out) {n : ℕ} (ψ : Fin n → (A.C.Q → F2) → ℂ)
    (hψ : ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1) {e : Fin n → H} (he : Orthonormal ℂ e)
    {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : ρ = ∑ k, vecMulVec (ψ k) (star (ψ k)))
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : FFNoise (ilevel A ρ L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) {η : ℝ}
    (Ψ₀ : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H)
    (hΨ₀ : ‖Ψ₀ - ∑ k, vec 0 (encN A ρ L (ψ k)) (e k)‖ ≤ η) :
    totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A ρ L).dec
        (regRec (ilevel A ρ L).B.prog p.1))) (N.evolution Ψ₀)) (A.adaptLaw ρ) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) +
        η * (2 + η) / 2 := by
  have hg := igood_level (hρ ▸ isDensity_mix A ψ hψ) L
  set v : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H :=
    ∑ k, vec 0 (encN A ρ L (ψ k)) (e k) with hv
  set f := fun p : Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q => A.C.readout
      ((ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)) with hf
  have h1 := statDist_ff_ent_aux A ψ hψ he hρ L hq₀ hsmall hth N hN hB
  have hv1 : ‖N.evolution v‖ = 1 := by
    rw [N.norm_evolution hg hN (ClearOff.sum _ fun k _ => vec_zero_clearOff _ _)]
    have h := norm_sq_sum_vec A ρ ψ he L
    rw [hψ] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)
  have hd : ‖N.evolution (Ψ₀ - v)‖ ≤ η :=
    (N.evolution.le_opNorm _).trans (by
      calc ‖N.evolution‖ * ‖Ψ₀ - v‖ ≤ 1 * η :=
            mul_le_mul (N.norm_evolution_le hg) hΨ₀ (norm_nonneg _) zero_le_one
        _ = η := one_mul η)
  have hη : 0 ≤ η := (norm_nonneg _).trans hΨ₀
  have h2 := sum_abs_outDistQ_add_sub_le f (N.evolution v) (N.evolution (Ψ₀ - v))
  rw [← map_add, add_sub_cancel, hv1] at h2
  have h3 : ‖N.evolution (Ψ₀ - v)‖ * (2 * 1 + ‖N.evolution (Ψ₀ - v)‖) ≤ η * (2 + η) := by
    have h0 := norm_nonneg (N.evolution (Ψ₀ - v))
    generalize ‖N.evolution (Ψ₀ - v)‖ = x at h0 hd ⊢
    calc x * (2 * 1 + x) ≤ η * (2 * 1 + x) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ η * (2 + η) := mul_le_mul_of_nonneg_left (by linarith only [hd]) hη
  have htri : totalVariationDistance (outDistQ f (N.evolution Ψ₀)) (A.adaptLaw ρ) ≤
      1 / 2 * ∑ o, |outDistQ f (N.evolution Ψ₀) o - outDistQ f (N.evolution v) o| +
        totalVariationDistance (outDistQ f (N.evolution v)) (A.adaptLaw ρ) := by
    simp only [totalVariationDistance_eq_half_mul]
    rw [← mul_add, ← sum_add_distrib]
    gcongr with o
    exact abs_sub_le _ _ _
  refine htri.trans ?_
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  generalize totalVariationDistance (outDistQ f (N.evolution v)) (A.adaptLaw ρ) = a at h1 ⊢
  generalize 1 / 2 * ∑ o, |outDistQ f (N.evolution Ψ₀) o - outDistQ f (N.evolution v) o| = b
    at h4 ⊢
  generalize (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1 = e
    at h1 ⊢
  linarith only [h1, h4]

/-- **Theorem 15.5 with feed-forward on bath-entangled encoded inputs, with its overhead**: for
every Clifford circuit with causal feed-forward `A` of `T` locations, every coherent amplitude
`0 < q < 1 / 10484640` and every accuracy `0 < δ ≤ 1`, there is a level `L` at which every
isometric causal coherent noise with feed-forward of amplitude `q` with outcome-independent
ideal bath dynamics, on every bath-entangled encoded input, gives an outcome distribution within
`4 δ` of the adaptive Born law on the reduced state, and the level-`L` circuit has at most
`450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`,
`c = 10484640`. -/
theorem exists_level_polylog_statDist_ff_ent (A : FCircuit Out) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (n : ℕ) (ψ : Fin n → (A.C.Q → F2) → ℂ), ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1 →
      ∀ e : Fin n → H, Orthonormal ℂ e →
      ∀ N : FFNoise (ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L) H q,
        (∀ κ, (N.N κ).IsIsometric) → (∀ κ, (N.N κ).BathIndep) →
          totalVariationDistance (outDistQ (fun p => A.C.readout
              ((ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L).dec
              (regRec (ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.prog p.1)))
              (N.evolution
                (∑ k, vec 0 (encN A (∑ k, vecMulVec (ψ k) (star (ψ k))) L (ψ k)) (e k))))
            (A.adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k)))) ≤ 4 * δ) ∧
      ∀ ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ, (Fintype.card (ilevel A ρ L).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card A.C.L := by
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (10484640 * δ)) /
    Real.log (1 / (10484640 * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  refine ⟨⌈Real.logb 2 x⌉₊, fun n ψ hψ e he N hN hB => ?_, fun ρ => ?_⟩
  · have hth : q ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hq1.le
    have h := statDist_ff_ent A ψ hψ he _ hq.le (small_cohS hq.le hq1.le) hth N hN hB
    have he' := polylog_level_le (Fintype.card A.C.L) hq hq1 hδ hδ1
    set ε := (1 + NonMarkovianLevel.towerRate cohS 1 q ⌈Real.logb 2 x⌉₊) ^
      Fintype.card A.C.L - 1 with hε_def
    have hε0 : 0 ≤ ε := by
      have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq.le ⌈Real.logb 2 x⌉₊
      have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q ⌈Real.logb 2 x⌉₊) ^
          Fintype.card A.C.L := one_le_pow₀ (by linarith)
      simp only [ε]
      linarith
    refine h.trans ?_
    nlinarith
  · have h1 : (Fintype.card (ilevel A ρ ⌈Real.logb 2 x⌉₊).B.L : ℝ) ≤
        ((450 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) * Fintype.card A.C.L := by
      exact_mod_cast card_ilevel_le ρ _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450) hx1
    push_cast
    exact h2

end FF

end QEnt
