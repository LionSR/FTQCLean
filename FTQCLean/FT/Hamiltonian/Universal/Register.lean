/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Levels157Decoder
import FTQCLean.FT.Hamiltonian.MagicTower.DistGramLeaf
import FTQCLean.FT.Hamiltonian.UniformDecoder.Deviation.Wait
import FTQCLean.FT.Hamiltonian.Coherent.WaitStab
import FTQCLean.FT.Tower.Magic.Local

/-!
# Lemma 15.7 for circuits with a register input: decoders and two simple steps

A circuit whose gates include magic-state injection takes some of its qubits as an input (the
register). This file defines the decoders of Lemma 15.7 for such circuits: one record-respecting
isometry that maps, for every state of the register and every fault path of the larger circuit,
the fault runs from the encoded register to combinations of fault runs of the smaller circuit
from the register, on the bad set of the fault path. Such decoders compose. Two of the steps of a
level of the tower are proved here:

* the waits that fill a schedule are absorbed in the locations before them on their qubits;
* the waits on unprepared qubits outside the register may be replaced by preparations.

## Main definitions

* `QHam.runR`: the span of the fault runs of a circuit from a given state of its qubits.
* `QHam.IsRegDecoder`: a decoder for all fault paths and all states of the register.

## Main statements

* `QHam.nprod_perm`: two orders of a program that respect one schedule give the same product.
* `QHam.IsRegDecoder.comp`: decoders compose.
* `QHam.isRegDecoder_waitSplit`: the decoder that absorbs the waits of a filled circuit.
* `QHam.exists_unprepT`: the decoder that turns preparations of idle qubits into waits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj

variable {Out : Type}

/-! ### Fault runs from a state of the qubits -/

/-- **The span of the fault runs on `Φ` of a circuit** from the state `x` of its qubits. -/
def runR (D : STower.Circuit Out) (Φ : Finset D.L) (x : (D.Q → F2) → ℂ) :
    Submodule ℂ (Cfg D.L D.Q → ℂ) :=
  Submodule.span ℂ ((fun M => runF (cfgOf x) D.prog M) '' Frames D Φ)

/-- The amplitudes of a run of a circuit from the state `x` are those of the product of the
location operators applied to `x`. -/
theorem runF_circuit_apply (D : STower.Circuit Out) (x : (D.Q → F2) → ℂ)
    (M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (p : Cfg D.L D.Q) :
    runF (cfgOf x) D.prog M p = (nprod M D.prog p.1 *ᵥ x) p.2 := by
  rw [runF_cfgOf_apply M x D.prog D.nodup p]
  exact ite_eq_left fun l hl => absurd (D.complete l) hl

/-- The span of the fault runs grows with the fault path. -/
theorem runR_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ')
    (x : (D.Q → F2) → ℂ) : runR D Φ x ≤ runR D Φ' x :=
  Submodule.span_mono (Set.image_mono (frames_mono D h))

/-- The state of the qubits with the register `φ` at `ι` and `|0⟩` elsewhere. -/
noncomputable def inpR {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
    (ι : R → Q)
    (φ : (R → F2) → ℂ) : (Q → F2) → ℂ :=
  isoM ι *ᵥ φ

/-- **A decoder from the circuit `F` to the circuit `E` for all fault paths and all states of the
register** (Gottesman, Lemma 15.7, eqs. (15.63) and (15.67), for circuits with an input): `inF`
and `inE` embed the states of the register in the states of the qubits, `bad` maps the fault paths
and `dr` the records; `J` is the junk. -/
structure IsRegDecoder {V : Type} (F E : STower.Circuit Out) (inF : V → (F.Q → F2) → ℂ)
    (inE : V → (E.Q → F2) → ℂ) (bad : Finset F.L → Finset E.L)
    (dr : (F.L → Bool) → E.L → Bool) (J : Type) [Fintype J]
    (Dec : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)) : Prop where
  /-- It preserves the inner product and maps the record `r` to the record `dr r`. -/
  isRec : IsRecDecoder (fun p : Cfg F.L F.Q => dr (regRec F.prog p.1))
    (fun q : Cfg E.L E.Q => regRec E.prog q.1) Dec
  /-- It maps the fault runs on `Φ` to combinations of fault runs on `bad Φ`, for every state of
  the register. -/
  mem : ∀ (φ : V) (Φ : Finset F.L) (ξ : Cfg F.L F.Q → ℂ), ξ ∈ runR F Φ (inF φ) →
    Dec ξ ∈ slices J (runR E (bad Φ) (inE φ))

/-- It is enough to decode the fault runs. -/
theorem mem_slices_of_frames {F E : STower.Circuit Out} {x : (F.Q → F2) → ℂ}
    {y : (E.Q → F2) → ℂ} {Φ : Finset F.L} {Ω : Finset E.L} {J : Type}
    {Dec : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)}
    (h : ∀ M ∈ Frames F Φ, Dec (runF (cfgOf x) F.prog M) ∈ slices J (runR E Ω y))
    {ξ : Cfg F.L F.Q → ℂ} (hξ : ξ ∈ runR F Φ x) : Dec ξ ∈ slices J (runR E Ω y) := by
  refine (Submodule.span_le (p := (slices J (runR E Ω y)).comap Dec)).mpr ?_ hξ
  rintro _ ⟨M, hM, rfl⟩
  exact h M hM

/-- **Decoders for all states of the register compose.** -/
theorem IsRegDecoder.comp {V : Type} {F E C : STower.Circuit Out} {inF : V → (F.Q → F2) → ℂ}
    {inE : V → (E.Q → F2) → ℂ} {inC : V → (C.Q → F2) → ℂ} {bad₁ : Finset F.L → Finset E.L}
    {dr₁ : (F.L → Bool) → E.L → Bool} {J₁ : Type} [Fintype J₁]
    {D₁ : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J₁ → ℂ)} {bad₂ : Finset E.L → Finset C.L}
    {dr₂ : (E.L → Bool) → C.L → Bool} {J₂ : Type} [Fintype J₂]
    {D₂ : (Cfg E.L E.Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J₂ → ℂ)}
    (h₁ : IsRegDecoder F E inF inE bad₁ dr₁ J₁ D₁) (h₂ : IsRegDecoder E C inE inC bad₂ dr₂ J₂ D₂) :
    IsRegDecoder F C inF inC (fun Φ => bad₂ (bad₁ Φ)) (fun r => dr₂ (dr₁ r)) (J₂ × J₁)
      (compDec D₁ D₂) where
  isRec := IsRecDecoder.comp dr₂ (fun _ => rfl) h₁.isRec h₂.isRec
  mem φ Φ ξ hξ j := h₂.mem φ (bad₁ Φ) _ (h₁.mem φ Φ ξ hξ j.2) j.1

/-- A decoder for all states `V` serves the states given by a map to `V`. -/
theorem IsRegDecoder.comap {V V' : Type} {F E : STower.Circuit Out} {inF : V → (F.Q → F2) → ℂ}
    {inE : V → (E.Q → F2) → ℂ} {bad : Finset F.L → Finset E.L}
    {dr : (F.L → Bool) → E.L → Bool} {J : Type} [Fintype J]
    {Dec : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)}
    (h : IsRegDecoder F E inF inE bad dr J Dec) (g : V' → V) :
    IsRegDecoder F E (fun v => inF (g v)) (fun v => inE (g v)) bad dr J Dec :=
  ⟨h.isRec, fun v => h.mem (g v)⟩

/-- The state with the register on `ι` vanishes unless the qubits outside a set containing the
image of `ι` are `0`. -/
theorem zeroOff_inpR {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
    {ι : R → Q} {T : Finset Q} (hT : ∀ r, ι r ∈ T) (φ : (R → F2) → ℂ) :
    ZeroOff T (inpR ι φ) := by
  intro y hy q hq
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hy
  have h1 : y = ext ι t := by
    by_contra hne
    exact left_ne_zero_of_mul ht (ite_eq_right hne)
  rw [h1]
  exact ext_off t fun ⟨r, hr⟩ => hq (hr ▸ hT r)

/-! ### Two orders of one scheduled program -/

section Perm

variable {L Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Two orders of a program that respect one schedule give the same product** of the location
operators, if the operator of every location acts on the qubits of the location. -/
theorem nprod_perm (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (τ : L → ℕ) (s : L → Bool) :
    ∀ {P P' : List (L × CSSTower.Op Q)}, P.Perm P' → IsSched P τ → IsSched P' τ →
      (∀ y ∈ P, ∀ b, IsLocalMat (opSupp y.2) (N y.1 b)) → nprod N P s = nprod N P' s
  | [], P', h, _, _, _ => by rw [List.nil_perm.mp h]
  | x :: P, P', h, h1, h2, hN => by
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    have hp : P.Perm (A ++ B) := (List.perm_cons x).mp (h.trans List.perm_middle)
    rw [IsSched, List.pairwise_cons] at h1
    have h3 : (A ++ B).Pairwise fun x y => ¬ Disjoint (opSupp x.2) (opSupp y.2) →
        τ x.1 < τ y.1 := h2.sublist ((List.sublist_cons_self x B).append_left A)
    have hc : Commute (N x.1 (s x.1)) (nprod N A s) := by
      refine commute_nprod (fun a ha t => ?_) s
      have haP : a ∈ P := hp.symm.subset (List.mem_append_left _ ha)
      refine (hN x List.mem_cons_self _).commute (hN a (List.mem_cons_of_mem _ haP) t) ?_
      by_contra hd
      have e1 := h1.1 a haP hd
      have e2 := (List.pairwise_append.mp h2).2.2 a ha x List.mem_cons_self fun h => hd h.symm
      omega
    rw [nprod_cons, nprod_perm N τ s hp h1.2 h3 fun y hy => hN y (List.mem_cons_of_mem _ hy),
      nprod_append, nprod_append, nprod_cons, Matrix.mul_assoc, Matrix.mul_assoc, hc.eq]

end Perm

/-! ### Absorbing the waits of a filled circuit -/

section Waits

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- The waits attributed to a location, in the order of their steps. -/
noncomputable def swaits (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (l : L) :
    List ((L ⊕ WCell P τ) × CSSTower.Op Q) :=
  ((waitsOf P τ l).insertionSort fun w w' => w.val.1 ≤ w'.val.1).map
    fun w => (Sum.inr w, Op.wait w.val.2)

theorem mem_swaits {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {l : L}
    {e : (L ⊕ WCell P τ) × CSSTower.Op Q} :
    e ∈ swaits P τ l ↔ ∃ w : WCell P τ, wprev P τ w = l ∧ e = (Sum.inr w, Op.wait w.val.2) := by
  simp only [swaits, List.mem_map, List.mem_insertionSort, waitsOf, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨w, h, he⟩ => ⟨w, h, he.symm⟩, fun ⟨w, h, he⟩ => ⟨w, h, he.symm⟩⟩

/-- **The program with the waits after the locations they are attributed to**, in the order of
their steps. -/
noncomputable def sgprog (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    List ((L ⊕ WCell P τ) × CSSTower.Op Q) :=
  P.flatMap fun x => (Sum.inl x.1, x.2) :: swaits P τ x.1

theorem gprog_perm_sgprog (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    (gprog P τ).Perm (sgprog P τ) := by
  unfold gprog sgprog
  exact List.Perm.flatMap_left _ fun x _ =>
    ((List.perm_insertionSort _ _).symm.map _).cons _

/-- The program with the waits after their locations respects the schedule. -/
theorem isSched_sgprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    (hP : (P.map Prod.fst).Nodup) : IsSched (sgprog P τ) (wtime P τ) := by
  have h1 := (List.pairwise_flatMap.mp (sched_gprog hτ hP))
  have mem_of : ∀ {l : L} {e}, e ∈ swaits P τ l →
      e ∈ (waitsOf P τ l).map fun w => ((Sum.inr w : L ⊕ WCell P τ), Op.wait w.val.2) :=
    fun {l e} he => by
      obtain ⟨w, hw, rfl⟩ := mem_swaits.mp he
      exact List.mem_map.mpr ⟨w, by simp [waitsOf, hw], rfl⟩
  rw [IsSched, sgprog, List.pairwise_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun e he hd => ?_, ?_⟩
    · have h2 := h1.1 x hx
      rw [List.pairwise_cons] at h2
      exact h2.1 e (mem_of he) hd (Or.inl rfl)
    · rw [swaits, List.pairwise_map]
      have hs : ((waitsOf P τ x.1).insertionSort fun w w' => w.val.1 ≤ w'.val.1).Pairwise
          fun w w' => w.val.1 ≤ w'.val.1 := List.pairwise_insertionSort _ _
      have hn : ((waitsOf P τ x.1).insertionSort fun w w' => w.val.1 ≤ w'.val.1).Pairwise
          fun w w' => w ≠ w' :=
        (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.nodup_toList _)
      refine (hs.and hn).imp fun {w w'} h hd => ?_
      simp only [opSupp, Finset.disjoint_singleton, not_not] at hd
      refine lt_of_le_of_ne h.1 fun he => h.2 (Subtype.ext (Prod.ext (Fin.ext he) hd))
  · refine (h1.2.and hτ).imp_of_mem fun {x y} hx hy h e he e' he' hd => ?_
    have hyx : ∀ {z : L × CSSTower.Op Q} {e}, e ∈ (Sum.inl z.1, z.2) :: swaits P τ z.1 →
        e ∈ (Sum.inl z.1, z.2) ::
          (waitsOf P τ z.1).map fun w => ((Sum.inr w : L ⊕ WCell P τ), Op.wait w.val.2) :=
      fun {z e} he => (List.mem_cons.mp he).elim (fun h => h ▸ List.mem_cons_self)
        fun h => List.mem_cons_of_mem _ (mem_of h)
    by_cases hl : e.1.isLeft ∨ e'.1.isLeft
    · exact h.1 e (hyx he) e' (hyx he') hd hl
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd (Or.inl rfl) hl
      rcases List.mem_cons.mp he' with rfl | he'
      · exact absurd (Or.inr rfl) hl
      obtain ⟨w, hw, rfl⟩ := mem_swaits.mp he
      obtain ⟨w', hw', rfl⟩ := mem_swaits.mp he'
      have wq : ∀ {z : L × CSSTower.Op Q} {v : WCell P τ}, z ∈ P → wprev P τ v = z.1 →
          v.val.2 ∈ opSupp z.2 := fun {z v} hz hv => by
        obtain ⟨u, hu, huv, hq, -⟩ := isPrev_wattr P τ v
        obtain rfl : u = z := List.inj_on_of_nodup_map hP hu hz (huv.trans hv)
        exact hq
      simp only [opSupp, Finset.disjoint_singleton, not_not] at hd
      have h3 := h.2 (Finset.not_disjoint_iff.mpr ⟨_, wq hx hw, hd ▸ wq hy hw'⟩)
      obtain ⟨-, -, -, -, -, hmax⟩ := isPrev_wattr P τ w
      obtain ⟨-, -, -, -, hlt, -⟩ := isPrev_wattr P τ w'
      have hmax' := hmax y hy (hd ▸ wq hy hw')
      have e1 : wattr P τ (Sum.inr w) = x.1 := hw
      have e2 : wattr P τ (Sum.inr w') = y.1 := hw'
      rw [e1] at hmax'
      rw [e2] at hlt
      change (w.val.1 : ℕ) < w'.val.1
      omega

/-- **The operator of a location with the waits attributed to it**, at the bits `t` of the cells
of the waits: the operators of the waits, in their order, after that of the location. -/
noncomputable def waitOp (P : List (L × CSSTower.Op Q)) (τ : L → ℕ)
    (N : L ⊕ WCell P τ → Bool → Matrix (Q → F2) (Q → F2) ℂ) (t : WCell P τ → Bool) (l : L)
    (b : Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  nprod N (swaits P τ l) (Sum.elim (fun _ => false) t) * N (Sum.inl l) b

/-- **The product along the filled program** is the product along the program of the operators
with their waits. -/
theorem nprod_wprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    (hP : (P.map Prod.fst).Nodup) (N : L ⊕ WCell P τ → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hN : ∀ y ∈ wprog P τ, ∀ b, IsLocalMat (opSupp y.2) (N y.1 b)) (s : L → Bool)
    (t : WCell P τ → Bool) :
    nprod N (wprog P τ) (Sum.elim s t) = nprod (waitOp P τ N t) P s := by
  rw [nprod_perm N (wtime P τ) _ ((wprog_perm_gprog τ hP).trans (gprog_perm_sgprog P τ))
    (isSched_wprog hτ) (isSched_sgprog hτ hP) hN]
  have key : ∀ R : List (L × CSSTower.Op Q), nprod N
      (R.flatMap fun x => (Sum.inl x.1, x.2) :: swaits P τ x.1) (Sum.elim s t) =
        nprod (waitOp P τ N t) R s := by
    intro R
    induction R using List.reverseRecOn with
    | nil => rfl
    | append_singleton R x ih =>
      rw [List.flatMap_append, nprod_append, ih, nprod_snoc, List.flatMap_singleton, nprod_cons]
      congr 2
      refine nprod_congr_reg N fun y hy => ?_
      obtain ⟨w, -, rfl⟩ := mem_swaits.mp hy
      rfl
  exact key P

/-- The waits attributed to a location whose operators are `1` at their bits give the product
`1`. -/
theorem nprod_swaits_eq_one {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {l : L}
    (N : L ⊕ WCell P τ → Bool → Matrix (Q → F2) (Q → F2) ℂ) (t : WCell P τ → Bool)
    (h : ∀ w, wprev P τ w = l → N (Sum.inr w) (t w) = 1) :
    nprod N (swaits P τ l) (Sum.elim (fun _ => false) t) = 1 := by
  have key : ∀ R : List ((L ⊕ WCell P τ) × CSSTower.Op Q), (∀ y ∈ R, y ∈ swaits P τ l) →
      nprod N R (Sum.elim (fun _ => false) t) = 1 := by
    intro R
    induction R using List.reverseRecOn with
    | nil => exact fun _ => rfl
    | append_singleton R y ih =>
      intro hR
      obtain ⟨w, hwl, rfl⟩ := mem_swaits.mp (hR y (by simp))
      rw [nprod_snoc, ih fun y hy => hR y (by simp [hy])]
      exact (mul_one _).trans (h w hwl)
  exact key _ fun _ h => h

/-- The operator of a location with its waits acts on the qubits of the location. -/
theorem isLocalMat_waitOp {P : List (L × CSSTower.Op Q)} {τ : L → ℕ}
    (hP : (P.map Prod.fst).Nodup) (N : L ⊕ WCell P τ → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hN : ∀ y ∈ wprog P τ, ∀ b, IsLocalMat (opSupp y.2) (N y.1 b)) (t : WCell P τ → Bool)
    {x : L × CSSTower.Op Q} (hx : x ∈ P) (b : Bool) :
    IsLocalMat (opSupp x.2) (waitOp P τ N t x.1 b) := by
  refine IsLocalMat.mul (isLocalMat_nprod (fun y hy b => ?_) _)
    (hN _ (mem_wprog.mpr (Or.inl ⟨x, hx, rfl⟩)) b)
  obtain ⟨w, hwl, rfl⟩ := mem_swaits.mp hy
  refine (hN _ (mem_wprog.mpr (Or.inr ⟨w, rfl⟩)) b).mono ?_
  obtain ⟨u, hu, huw, hq, -⟩ := isPrev_wattr P τ w
  obtain rfl : u = x := List.inj_on_of_nodup_map hP hu hx (huw.trans hwl)
  exact singleton_subset_iff.mpr hq

end Waits

/-- The amplitudes of the filled circuit sorted by the bits of the cells of the waits. -/
def waitSplit (F : STower.Circuit Out) (τ : F.L → ℕ) :
    (Cfg (wfill F τ).L (wfill F τ).Q → ℂ) →ₗ[ℂ]
      (Cfg F.L F.Q × (WCell F.prog τ → Bool) → ℂ) where
  toFun ξ q := ξ (Sum.elim q.1.1 q.2, q.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Absorbing the waits of a filled circuit** (part of Lemma 15.7 for one level): for all states
of the qubits, the fault runs of the circuit with its waiting steps on `Φ` are, at every value of
the cells of the waits, fault runs of the circuit on the locations to which the locations of `Φ`
are attributed. -/
theorem isRegDecoder_waitSplit (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ) :
    IsRegDecoder (wfill F τ) F (fun φ : (F.Q → F2) → ℂ => φ) (fun φ => φ)
      (fun Φ => Φ.image (wattr F.prog τ)) (fun r l => r (Sum.inl l)) (WCell F.prog τ → Bool)
      (waitSplit F τ) where
  isRec := by
    refine ⟨fun ξ ξ' => ?_, fun p q h => ?_⟩
    · refine Fintype.sum_equiv
        { toFun := fun q : Cfg F.L F.Q × (WCell F.prog τ → Bool) =>
            ((Sum.elim q.1.1 q.2, q.1.2) : Cfg (wfill F τ).L (wfill F τ).Q)
          invFun := fun p => ((fun l => p.1 (Sum.inl l), p.2), fun c => p.1 (Sum.inr c))
          left_inv := fun _ => rfl
          right_inv := fun p => Prod.ext (funext fun l => by cases l <;> rfl) rfl } _ _
        fun _ => rfl
    · have e : ((Sum.elim q.1.1 q.2, q.1.2) : Cfg (wfill F τ).L (wfill F τ).Q) = p := by
        by_contra hne
        exact h (Pi.single_eq_of_ne hne 1)
      rw [← e]
      exact funext fun l => (regRec_wfill F τ (Sum.elim q.1.1 q.2) l).symm
  mem φ Φ ξ hξ := by
    refine mem_slices_of_frames (fun M hM t => ?_) hξ
    have hloc : ∀ y ∈ wprog F.prog τ, ∀ b, IsLocalMat (opSupp y.2) (M y.1 b) := fun y hy b =>
      (frames_mono _ (subset_univ Φ) hM y hy).2 (mem_univ _) b
    have hrun : (fun q : Cfg F.L F.Q => waitSplit F τ (runF (cfgOf φ) (wfill F τ).prog M) (q, t)) =
        runF (cfgOf φ) F.prog (waitOp F.prog τ M t) := by
      funext q
      rw [runF_circuit_apply]
      exact (runF_circuit_apply (wfill F τ) φ M _).trans
        (congrArg (fun K => (K *ᵥ φ) q.2) (nprod_wprog hτ F.nodup M hloc q.1 t))
    have hw : ∀ c : WCell F.prog τ, Sum.inr c ∉ Φ →
        M (Sum.inr c) = fun b => if b then 0 else 1 := fun c hc => by
      have hmem : (Sum.inr c, Op.wait c.val.2) ∈ wprog F.prog τ :=
        mem_wprog.mpr (Or.inr ⟨c, rfl⟩)
      rw [(hM _ hmem).1 hc]
      funext b
      refine (congrFun (skraus_wait false false false false c.val.2) b).trans ?_
      cases b <;> rfl
    change (fun q : Cfg F.L F.Q => waitSplit F τ (runF (cfgOf φ) (wfill F τ).prog M) (q, t)) ∈ _
    by_cases ht : ∃ c : WCell F.prog τ, Sum.inr c ∉ Φ ∧ t c = true
    · obtain ⟨c, hc, htc⟩ := ht
      have h0 : (fun q : Cfg F.L F.Q =>
          waitSplit F τ (runF (cfgOf φ) (wfill F τ).prog M) (q, t)) = 0 := by
        funext q
        have hmem : (Sum.inr c, Op.wait c.val.2) ∈ wprog F.prog τ :=
          mem_wprog.mpr (Or.inr ⟨c, rfl⟩)
        refine (runF_circuit_apply (wfill F τ) φ M _).trans ?_
        have e : nprod M (wfill F τ).prog (Sum.elim q.1 t) = 0 :=
          nprod_eq_zero hmem (by rw [hw c hc]; simp [htc])
        exact (congrArg (fun K => (K *ᵥ φ) q.2) e).trans (congrFun (zero_mulVec φ) q.2)
      rw [h0]
      exact zero_mem _
    · push Not at ht
      rw [hrun]
      refine Submodule.subset_span ⟨_, fun x hx => ⟨fun hxΩ => ?_, fun _ b => ?_⟩, rfl⟩
      · have hmem : (Sum.inl x.1, x.2) ∈ wprog F.prog τ := mem_wprog.mpr (Or.inl ⟨x, hx, rfl⟩)
        have hxΦ : (Sum.inl x.1 : F.L ⊕ WCell F.prog τ) ∉ Φ := fun h =>
          hxΩ (mem_image.mpr ⟨_, h, rfl⟩)
        have h1 : nprod M (swaits F.prog τ x.1) (Sum.elim (fun _ => false) t) = 1 := by
          refine nprod_swaits_eq_one M t fun w hwl => ?_
          have hwΦ : (Sum.inr w : F.L ⊕ WCell F.prog τ) ∉ Φ := fun h =>
            hxΩ (mem_image.mpr ⟨_, h, hwl⟩)
          have htw : t w = false := by simpa using ht w hwΦ
          rw [hw w hwΦ, htw]
          rfl
        funext b
        have h2 : M (Sum.inl x.1) b = idealK F x b := congrFun ((hM _ hmem).1 hxΦ) b
        exact (congrArg₂ (· * ·) h1 h2).trans (one_mul _)
      · exact isLocalMat_waitOp F.nodup M hloc t hx b

/-! ### Waits on idle qubits -/

/-- **One isometry from the fault runs of the circuit with the idle qubits prepared to those of
the circuit**, for all sets of locations and all states of the qubits that vanish unless the qubits
outside `T` are `0`: `MInj.fixT` turns the waits on qubits outside `T` before their first use
into preparations. The gates and measurements act on qubits of `T` or prepared qubits. -/
theorem exists_unprepT (F : STower.Circuit Out) (T : Finset F.Q)
    {S : Set F.Q} (hST : S ⊆ ↑T) (hF : PrepFirstH F.gates S F.prog) :
    ∃ Dec : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg F.L F.Q × Unit → ℂ),
      IsRegDecoder (fixT F T) F (fun φ : {φ : (F.Q → F2) → ℂ // ZeroOff T φ} => φ.val)
        (fun φ => φ.val) id id Unit Dec := by
  obtain ⟨U, hU⟩ := exists_isUnprep F.basis F.had F.ph F.dg F.prog T S ∅ hST
    (empty_subset _) (by simp) F.nodup hF
  refine ⟨isoDec U, ⟨⟨fun ξ ξ' => (Fintype.sum_prod_type _).trans ?_, fun p q h => ?_⟩,
    fun φ Φ ξ hξ => ?_⟩⟩
  · simpa [isoDec_apply] using hU.inner ξ ξ'
  · refine Eq.trans ?_ (regRec_fixP_eq T F.prog p.1).symm
    refine regRec_congr_of_meas _ fun x hx q' hq => hU.cells p q.1 h x.1 fun y hy hyx => ?_
    rw [List.inj_on_of_nodup_map F.nodup hy hx hyx, hq]
    rfl
  · refine mem_slices_of_frames (F := fixT F T) (E := F) (x := φ.val) (y := φ.val) (Φ := Φ)
      (Ω := Φ) (Dec := isoDec U) (fun M hM _ => ?_) hξ
    have hM₁ : ∀ x ∈ fixP T F.prog, LocOK F.basis F.had F.ph F.dg Φ x (M x.1) := fun x hx =>
      ⟨fun h => (hM x hx).1 h, fun h => (hM x hx).2 h⟩
    obtain ⟨M', hM', hrun⟩ := hU.runs Φ M hM₁
    refine Submodule.subset_span ⟨M', hM', ?_⟩
    have hz : ∀ s : F.L → Bool, ZeroOff T fun y => (cfgOf φ.val : Cfg F.L F.Q → ℂ) (s, y) := by
      intro s y hy q hq
      simp only [cfgOf, ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
      exact φ.property y hy.2 q hq
    have e : qopL (rotK ∅) (cfgOf φ.val : Cfg F.L F.Q → ℂ) = cfgOf φ.val := by
      funext p
      rw [qopL_apply, rotK_empty, one_mulVec]
    refine Eq.trans ?_ (hrun (cfgOf φ.val) hz).symm
    rw [e]
    rfl

end QHam
