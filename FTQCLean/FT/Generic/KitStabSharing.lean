/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.AmplitudeClasses
import FTQCLean.FT.Generic.KitStabUniv
import FTQCLean.FT.Generic.RegisterSharing
import FTQCLean.FT.RoutedCP.Rates

/-!
# Universal computation with several qubits of the program in one register

In `StabKit.threshold_tower_regs_instrument` every qubit of the program is one logical qubit of its
own block of the highest level. Here the qubits of
the program are placed at arbitrary logical qubits of blocks of the highest level, `e`, with one
condition: a block that holds raw magic states holds no other qubit of the program and at most `a`
raw magic states, of the same factory or of different ones (`Kit.KSpec.Apart`). A fault of a
preparation acts on the whole block, so all its raw magic states can fail together, and the
threshold depends on `a`; for `a = 1` it is that of the program with one qubit in every block. For a
code with `k ≥ 2` logical qubits all the qubits other than the raw magic states fit into one block
from some level on (`StabKit.exists_towPlace`).

## Main definitions

* `StabKit.towPlace`: a circuit on qubits as a circuit on the systems of the highest level, the
  qubit `b` being the logical qubit `e b`.
* `StabKit.shareThreshold`: a threshold for `a` raw magic states in one block.

## Main statements

* `StabKit.sharedTol_place_wordSpec`: **the distillation program tolerates faults that act on all
  raw magic states of a block.**
* `StabKit.threshold_tower_shared_cliffordT`, `StabKit.threshold_tower_shared_gateSet`: **Theorem
  14.7 for the concatenation of a stabilizer code with all its logical qubits at every level**, with
  several raw magic states in one block and several other qubits of the program in one block.
* `StabKit.threshold_tower_place_cliffordT`, `StabKit.threshold_tower_place_gateSet`: the case of
  raw magic states that are alone in their blocks.
* `StabKit.exists_towPlace`: a placement in which all qubits other than the raw magic states share
  one block.

**Scope restriction (idle qubits of the program):** the gadgets have a wait location on every idle
physical qubit, but the program of a word `StabKit.wordSpec` lists one location after another and
has no wait locations between them. This restricts `MemTower.FProg.kindTol_uProg_of_registers`,
`StabKit.sharedTol_place_wordSpec`, `StabKit.exists_level_tower_of_apart`,
`StabKit.threshold_tower_shared_cliffordT`, `StabKit.threshold_tower_shared_gateSet`,
`StabKit.threshold_tower_place_cliffordT` and `StabKit.threshold_tower_place_gateSet`. The placement
`StabKit.towPlace`, the qubits `MemTower.FProg.progWire` and the threshold `StabKit.shareThreshold`
carry no such restriction. The program with a wait location on every idle qubit is
`StabKit.magicSpec` of `FTQCLean.FT.Generic.KitStabMagicHam`.
`StabKit.threshold_tower_regs_instrument` is the theorem for programs in time steps with a wait
location on every idle qubit, for block-local noise and for noise with a shared environment, with
one qubit of the program in each block of the highest level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorems 10.4, 13.3, 14.7 and 15.1, eq. (14.61), Sections 13.3–13.5 and 14.3.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower.FProg

open HilbertStrip MemEC CSSTower MTower MInj DistillTower MagicRealize CDist AmplitudeRep

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The qubit that the location `n` of the beginning of the program of a word prepares. -/
noncomputable def progWire (gl : List (RGate κ)) (r n : ℕ) : WQ gl r :=
  (univ : Finset (WQ gl r)).toList.getD n (.inr none)

theorem progWire_eq (gl : List (RGate κ)) (r : ℕ) {n : ℕ}
    (hn : n < (univ : Finset (WQ gl r)).toList.length) :
    progWire gl r n = (univ : Finset (WQ gl r)).toList[n] :=
  List.getD_eq_getElem _ _ hn

theorem progWire_resetLoc (gl : List (RGate κ)) (r : ℕ) (x : WQ gl r) :
    progWire gl r (resetLoc x) = x := by
  rw [progWire_eq gl r (by simpa using resetLoc_lt x)]
  exact getElem_resetLoc x

/-- Different locations of the beginning of the program prepare different qubits. -/
theorem progWire_inj (gl : List (RGate κ)) (r : ℕ) {m n : ℕ} (hm : m < Fintype.card (WQ gl r))
    (hn : n < Fintype.card (WQ gl r)) (h : progWire gl r m = progWire gl r n) : m = n := by
  rw [progWire_eq gl r (by simpa using hm), progWire_eq gl r (by simpa using hn)] at h
  exact (Finset.nodup_toList _).getElem_inj_iff.1 h

/-- **The program of a word tolerates faults that act on several raw magic states** (Gottesman,
Sections 13.3–13.5 and Definition 14.1): let the qubits of the program be distributed over
registers, `reg`, let every register of a raw magic state hold raw magic states only, at most `a`,
and let a fault at a preparation of a raw magic state act on its register. For
`(1 + x) ^ a ≤ 1 + y ^ a`, `y ≤ 1`, the program tolerates the rate `x` at these preparations as it
tolerates the rate `y` of faults that act on one raw magic state each. -/
theorem kindTol_uProg_of_registers (gl : List (RGate κ)) (r : ℕ) {V : Type} [DecidableEq V]
    (reg : WQ gl r → V) {a : ℕ}
    (hreg : ∀ x ∈ (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)).map
      ⟨Sum.inl, Sum.inl_injective⟩, #{x' | reg x' = reg x} ≤ a ∧ ∀ x', reg x' = reg x →
        x' ∈ (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)).map
          ⟨Sum.inl, Sum.inl_injective⟩)
    {S : Fin ((progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get)
      (Fac.depth r))).length + 2) → Finset (WQ gl r)}
    (hS : ∀ j, (uProg gl r).layout.blk j ⊆ S j)
    (hSr : ∀ j, (uProg gl r).injKind j = true → ∀ x, x ∈ S j ↔ reg x = reg (progWire gl r j))
    {x y : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : (1 + x) ^ a ≤ 1 + y ^ a) :
    ((uProg gl r).circuit.noisySharedAny S).KindTol (uProg gl r).injKind x
      (SteaneKit.distErr gl.length y r) (wordLaw gl) := by
  classical
  have hinj : ∀ j, (uProg gl r).injKind j = true →
      progWire gl r j ∈ (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)).map
        ⟨Sum.inl, Sum.inl_injective⟩ ∧ (j : ℕ) < Fintype.card (WQ gl r) := fun j hj => by
    obtain ⟨q, hq, hjq⟩ := (injKind_prog_iff _ _ j).1 hj
    have h3 : progWire gl r j = Sum.inl q := hjq ▸ progWire_resetLoc gl r _
    exact ⟨h3 ▸ mem_map_of_mem _ hq, hjq ▸ resetLoc_lt _⟩
  obtain ⟨r₀, -⟩ := CMCircuit.noisyViewAny_realizedIn_noisySharedAny (uProg gl r).circuit S
    ⟨Unit, CMCircuit.trivialViewLocalRealization
      (fun j m o => ((uProg gl r).gateLocal j m o).mono (hS j)) Unit fun _ => ()⟩
  refine .of_forall_confined r₀ fun I _ ν hpath hν => ?_
  have h2 := statDist_prog_comp_le_of_confined (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (plain_wordCirc gl r) h0 (S := S) (fun j hj x hx => ?_) ν hpath fun T G hG => ?_
  · rw [Fac.dep_depth, show (ccirc gl.get).adaptLaw (embed (cmag gl.get).ι sigmaT) = wordLaw gl from
      adaptLaw_ccirc_word gl] at h2
    have hk : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := Nat.cast_le.2 (card_TIdx_le gl.get)
    have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * y ^ 2 ^ r := by positivity
    exact h2.trans (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two))
  · exact (hreg _ (hinj j hj).1).2 x ((hSr j hj x).1 hx)
  · -- the locations of the preparations of the raw magic states of `T`
    have hlt : ∀ x : WQ gl r, resetLoc x < (progKs (wordCirc gl r) (leafSet (ccirc gl.get)
        (cmag gl.get) (Fac.depth r))).length + 2 := fun x => by
      have h3 := resetLoc_lt x
      have h4 : Fintype.card (WQ gl r) ≤ (progKs (wordCirc gl r) (leafSet (ccirc gl.get)
          (cmag gl.get) (Fac.depth r))).length := by
        rw [progKs, List.length_append, length_resetKs]
        exact Nat.le_add_right _ _
      omega
    let g : TIdx gl.get × (Fac.depth r).Lv → Fin ((progKs (wordCirc gl r) (leafSet (ccirc gl.get)
        (cmag gl.get) (Fac.depth r))).length + 2) := fun y =>
      ⟨resetLoc (Sum.inl (leafQ (ccirc gl.get) (cmag gl.get) (Fac.depth r) y) : WQ gl r), hlt _⟩
    have hg : Function.Injective g := fun y y' h =>
      leafQ_injective _ _ _ (Sum.inl_injective (resetLoc_injective (Fin.mk.inj_iff.mp h)))
    have hgi : ∀ y, (uProg gl r).injKind (g y) = true := fun y =>
      (injKind_prog_iff _ _ _).2 ⟨_, mem_image_of_mem _ (mem_univ y), rfl⟩
    have hgw : ∀ y, progWire gl r (g y) =
        Sum.inl (leafQ (ccirc gl.get) (cmag gl.get) (Fac.depth r) y) := fun y =>
      progWire_resetLoc gl r _
    have hW : IsLocallyBounded ν.pathWeight
        (fun j => if (uProg gl r).injKind j = true then x else 0) := fun T' => by
      by_cases hT : ∀ j ∈ T', (uProg gl r).injKind j = true
      · exact (ν.isLocalStochastic_pathWeight.isLocallyBounded T').trans
          (prod_le_prod₀ (fun j _ => ν.rate_nonneg j) fun j hj => by
            rw [ite_eq_left (hT j hj)]
            exact hν j (hT j hj))
      · push Not at hT
        obtain ⟨j, hj, hji⟩ := hT
        rw [ν.sum_pathWeight fun Φ => T' ⊆ Φ,
          filter_false_of_mem fun i _ hi => hji (hpath i j (hi hj)), sum_empty, norm_zero]
        exact prod_nonneg fun j _ => by split_ifs <;> [exact hx; exact le_rfl]
    have h5 := isLocallyBounded_shared (uProg gl r).injKind (fun j => reg (progWire gl r j))
      (m := a) (fun j hj => (card_le_card_of_injOn
        (fun j' : Fin ((progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get)
          (Fac.depth r))).length + 2) => progWire gl r j')
        (fun j' hj' => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj').2.2⟩) fun j₁ hj₁ j₂ hj₂ h12 =>
          Fin.ext (progWire_inj gl r (hinj j₁ (mem_filter.1 hj₁).2.1).2
            (hinj j₂ (mem_filter.1 hj₂).2.1).2 h12)).trans (hreg _ (hinj j hj).1).1)
      le_rfl hx h0 h1 h hW (T.image g)
    rw [sum_fiberwise_eq_sum_filter] at h5
    calc ∑ i ∈ G, ν.w i ≤ ∑ i with T.image g ⊆ univ.filter fun j => j ∈ ν.path i ∨
            (uProg gl r).injKind j = true ∧ ∃ i' ∈ ν.path i, (uProg gl r).injKind i' = true ∧
              reg (progWire gl r i') = reg (progWire gl r j), ν.w i := by
          refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.2 ⟨mem_univ i,
            fun L hL => mem_filter.2 ⟨mem_univ L, ?_⟩⟩) fun i _ _ => ν.w_nonneg i
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hL
          obtain ⟨j, hj, hjy⟩ := hG i hi y hy
          rcases hjy with hjy | hjy
          · exact .inl ((show j = g y from Fin.ext hjy) ▸ hj)
          · refine .inr ⟨hgi y, j, hj, hpath i j hj, ?_⟩
            rw [hgw]
            exact ((hSr j (hpath i j hj) _).1 hjy).symm
      _ = _ := (ν.sum_pathWeight fun Φ => T.image g ⊆ univ.filter fun j => j ∈ Φ ∨
            (uProg gl r).injKind j = true ∧ ∃ i' ∈ Φ, (uProg gl r).injKind i' = true ∧
              reg (progWire gl r i') = reg (progWire gl r j)).symm
      _ ≤ ∏ j ∈ T.image g, (if (uProg gl r).injKind j = true then y else 0) := by
          refine (Real.le_norm_self _).trans (le_of_eq_of_le (congrArg norm (sum_congr
            (filter_congr fun Φ _ => ?_) fun _ _ => rfl)) h5)
          simp only [mem_filter, mem_univ, true_and]
          exact iff_of_eq (congrArg (T.image g ⊆ ·) (Finset.ext fun j => by simp only [mem_filter]))
      _ = y ^ #T := by
          rw [prod_congr rfl fun j hj => ite_eq_left (by
            obtain ⟨y, -, rfl⟩ := mem_image.1 hj
            exact hgi y), prod_const, card_image_of_injective _ hg]

end MemTower.FProg

open HilbertStrip KitMeas MemEC MemTower FProg SteaneKit MagicRealize

namespace StabKit

open Kit MInj DistillTower CDist

/-- **A circuit on qubits as a circuit on registers of `k ^ (L + 1)` qubits**, the systems of the
level `L + 1` of the concatenation, the qubit `b` being the place `e b`. -/
noncomputable def towPlace {k : ℕ} {u : Prop} {Out : Type} (s : KSpec (alph u fun _ => ()) Out)
    (L : ℕ) {V : Type} [Fintype V] [DecidableEq V] (e : s.B ↪ V × Lam k L) :
    KSpec (towA k u (L + 1)) Out :=
  s.place e

/-- **From some level on all qubits other than the raw magic states fit into one register**, if the
code has at least two logical qubits; every raw magic state has a register of its own. -/
theorem exists_towPlace {k : ℕ} (hk : 2 ≤ k) {u : Prop} {Out : Type}
    (s : KSpec (alph u fun _ => ()) Out) :
    ∃ (J : Finset s.B) (L₁ : ℕ), (∀ b, b ∈ J ↔ ∃ i, isInj (s.circ.prog.sh i) = true ∧
      b ∈ s.circ.prog.blk i) ∧
        ∀ L ≥ L₁, ∃ e : s.B ↪ (J ⊕ Fin 1) × Lam k L, s.Alone e isInj := by
  classical
  have hJ : ∀ b, b ∈ (univ.filter fun b => ∃ i, isInj (s.circ.prog.sh i) = true ∧
      b ∈ s.circ.prog.blk i) ↔ ∃ i, isInj (s.circ.prog.sh i) = true ∧ b ∈ s.circ.prog.blk i :=
    fun b => by simp
  refine ⟨_, Fintype.card s.B, hJ, fun L hL => ?_⟩
  have hc : Fintype.card s.B ≤ Fintype.card (Lam k L) := by
    rw [card_lam]
    exact hL.trans ((Nat.lt_two_pow_self.le).trans ((Nat.pow_le_pow_left hk L).trans
      (Nat.pow_le_pow_right (by omega) L.le_succ)))
  have : Nonempty (Lam k L) := Fintype.card_pos_iff.1
    (lt_of_lt_of_le (Fintype.card_pos_iff.2 s.neB) hc)
  exact s.exists_alone isInj hJ (by rw [one_mul]; exact (card_le_univ _).trans hc)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : StabCode ι} {t : ℕ}

/-! ### Registers of raw magic states -/

/-- The circuit of the program with the readout of its classical memory. -/
theorem cm_wordSpec (gl : List (RGate κ)) (r : ℕ) :
    (wordSpec gl r).circ.cm = (uProg gl r).circuit :=
  (KSpec.cm_withRd _ _ _ fun _ _ => rfl).trans (cm_ofQSpec _)

theorem blk_wordSpec (gl : List (RGate κ)) (r : ℕ) (j : Fin ((wordSpec gl r).n + 2)) :
    (wordSpec gl r).circ.prog.blk j = (uProg gl r).layout.blk j :=
  congrFun (blk_ofQSpec (uProg gl r)) j

theorem isInj_sh_wordSpec (gl : List (RGate κ)) (r : ℕ) (j : Fin ((wordSpec gl r).n + 2)) :
    isInj ((wordSpec gl r).circ.prog.sh j) = (uProg gl r).injKind j :=
  isInj_sh_ofQSpec (uProg gl r) j

/-- The preparation of a raw magic state acts on one qubit. -/
theorem blk_wordSpec_of_isInj (gl : List (RGate κ)) (r : ℕ) {j : Fin ((wordSpec gl r).n + 2)}
    (hj : isInj ((wordSpec gl r).circ.prog.sh j) = true) :
    (wordSpec gl r).circ.prog.blk j = {progWire gl r j} := by
  rw [isInj_sh_wordSpec] at hj
  obtain ⟨q, -, hq⟩ := (injKind_prog_iff _ _ _).1 hj
  rw [blk_wordSpec, show progWire gl r j = Sum.inl q from hq ▸ progWire_resetLoc gl r _]
  exact blk_prog_resetLoc _ _ hq

/-- **The distillation program on registers tolerates faults that act on all raw magic states of a
register** (Gottesman, Sections 13.3–13.5 and Definition 14.1), if the registers of the raw magic
states hold no other qubit and at most `a` raw magic states each: for `(1 + x) ^ a ≤ 1 + y ^ a`,
`y ≤ 1`, the error at the rate `x` is that of distillation at the rate `y`. -/
theorem sharedTol_place_wordSpec (gl : List (RGate κ)) (r : ℕ) {V lam : Type} [Fintype V]
    [DecidableEq V] [Fintype lam] [DecidableEq lam] {e : (wordSpec gl r).B ↪ V × lam} {a : ℕ}
    (he : (wordSpec gl r).Apart e isInj a) {x y : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ y) (h1 : y ≤ 1)
    (h : (1 + x) ^ a ≤ 1 + y ^ a) :
    ((wordSpec gl r).place e).SharedTol (fun σ => isInj σ.1) x (distErr gl.length y r)
      (wordLaw gl) := by
  have hJ : ∀ q, q ∈ (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)).map
      ⟨Sum.inl, Sum.inl_injective⟩ ↔ ∃ j, isInj ((wordSpec gl r).circ.prog.sh j) = true ∧
        q ∈ (wordSpec gl r).circ.prog.blk j := by
    intro q
    constructor
    · intro hq
      obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
      have hlt : resetLoc (Sum.inl q' : WQ gl r) < (wordSpec gl r).n + 2 := by
        have h3 : resetLoc (Sum.inl q' : WQ gl r) < Fintype.card (WQ gl r) := resetLoc_lt _
        have h4 : Fintype.card (WQ gl r) ≤ (wordSpec gl r).n := by
          change Fintype.card (UQ (wordCirc gl r)) ≤ (progKs (wordCirc gl r) _).length
          rw [progKs, List.length_append, length_resetKs]
          exact Nat.le_add_right _ _
        omega
      refine ⟨⟨_, hlt⟩, ?_, ?_⟩
      · rw [isInj_sh_wordSpec]
        exact (injKind_prog_iff _ _ _).2 ⟨q', hq', rfl⟩
      · rw [blk_wordSpec]
        exact (blk_prog_resetLoc (wordCirc gl r) _ (x := Sum.inl q') rfl).ge
          (mem_singleton_self _)
    · rintro ⟨j, hj, hq⟩
      rw [isInj_sh_wordSpec] at hj
      obtain ⟨q', hq', hjq⟩ := (injKind_prog_iff _ _ _).1 hj
      rw [blk_wordSpec] at hq
      rw [mem_singleton.1 ((blk_prog_resetLoc (wordCirc gl r) _ hjq).le hq)]
      exact mem_map_of_mem _ hq'
  let R : Fin ((wordSpec gl r).n + 2) → Finset V := ((wordSpec gl r).place e).circ.prog.blk
  let S : Fin ((wordSpec gl r).n + 2) → Finset (WQ gl r) := fun j =>
    univ.filter fun b => (e b).1 ∈ R j
  have hS : ∀ j b, b ∈ S j ↔ ∃ b' ∈ (wordSpec gl r).circ.prog.blk j, (e b').1 = (e b).1 :=
    fun j b => (mem_filter.trans (and_iff_right (mem_univ b))).trans (KSpec.mem_blk_place_iff _ e)
  refine KSpec.sharedTol_place_of_kindTol (S := S) (fun j b hb => (hS j b).2 ⟨b, hb, rfl⟩)
    (fun j _ b => mem_filter.trans (and_iff_right (mem_univ b))) ?_
  rw [cm_wordSpec, show (fun j => isInj ((wordSpec gl r).circ.prog.sh j)) = (uProg gl r).injKind
    from funext (isInj_sh_wordSpec gl r)]
  refine kindTol_uProg_of_registers gl r (fun b => (e b).1) (fun q hq => ?_)
    (fun j b hb => (hS j b).2 ⟨b, (blk_wordSpec gl r j).ge hb, rfl⟩) (fun j hj b => ?_) hx h0 h1 h
  · obtain ⟨j, hj, hqj⟩ := (hJ q).1 hq
    exact ⟨(he j hj q hqj).1, fun q' h' => (hJ q').2 ((he j hj q hqj).2 q' h')⟩
  · have h3 := blk_wordSpec_of_isInj gl r ((isInj_sh_wordSpec gl r j).trans hj)
    refine (hS j b).trans ⟨fun ⟨b', hb', h'⟩ => ?_, fun h' =>
      ⟨_, h3.ge (mem_singleton_self _), h'.symm⟩⟩
    exact h'.symm.trans (congrArg (fun b => (e b).1) (mem_singleton.1 (h3.le hb')))

/-- **A threshold of the concatenation for `a` raw magic states in one register.** -/
noncomputable def shareThreshold (S : StabCode ι) (t a : ℕ) : ℝ :=
  min (towThreshold S t) (1 / (2 * a * (9 * (6 * wL S t)) * 420 ^ a))

omit [DecidableEq ι] in
theorem shareThreshold_pos (hk : 0 < S.numLogical) (t : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    0 < shareThreshold S t a := by
  have h1 := one_le_size S t
  have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  exact lt_min (towThreshold_pos hk t) (by positivity)

omit [DecidableEq ι] in
/-- **Below the threshold for `a` raw magic states in one register**, faults that make all of them
fail together have at most the rate of independent faults of the rate `1 / 420` each. -/
theorem shareRate_le {a : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ shareThreshold S t a) :
    (1 + 9 * (6 * wL S t) * p) ^ a ≤ 1 + (1 / 420 : ℝ) ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · norm_num
  have h1 := one_le_size S t
  have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h3 := hp.trans (min_le_right _ _)
  set c : ℝ := 9 * (6 * wL S t) with hc
  have hc0 : 0 < c := by positivity
  have h420 : (1 : ℝ) ≤ 420 ^ a := one_le_pow₀ (by norm_num)
  have h4 : 2 * (a * (c * p)) ≤ (1 / 420 : ℝ) ^ a := by
    rw [_root_.one_div_pow, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have h5 : (1 / 420 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h6 := one_add_pow_mul_sub_one_le (y := c * p) (Y := 0) (M := a) (k := 0)
    (δ := a * (c * p)) (by positivity) le_rfl (by simp) (by linarith)
  simp only [pow_zero, mul_one] at h6
  linarith

/-! ### The threshold theorems -/

/-- **Theorem 14.7 with raw magic states that share blocks, for a given rate `y`** (Gottesman,
Theorems 10.4, 13.3 and 14.7 with Sections 13.3–13.5 and 14.3): the statement of
`StabKit.threshold_tower_shared_cliffordT` for every rate `y < 1 / 105` with
`(1 + x) ^ a ≤ 1 + y ^ a`, `x` the rate at the preparations of the raw magic states and `a` the
number of raw magic states in one block. -/
theorem exists_level_tower_of_apart (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) {a : ℕ} {y : ℝ} (h0 : 0 ≤ y)
    (h1 : 105 * y < 1) (ha : (1 + 4 * (6 * wL S t) * p) ^ a ≤ 1 + y ^ a)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Apart e isInj a →
      ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towPlace (wordSpec gl r) L e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨r, hr⟩ := ((tendsto_distErr gl.length h0 h1).eventually_le_const (half_pos hε)).exists
  obtain ⟨L₀, h⟩ := exists_level_mul_le ((wordSpec gl r).n + 2) p (half_pos hε)
  refine ⟨r, L₀, fun L hL V _ _ e he I _ ν hν => ?_⟩
  have h2 := statDist_tower_regs_le_of_fragTol hk hd ht (s := towPlace (wordSpec gl r) L e)
    (sharedTol_place_wordSpec gl r he (by positivity) h0 (by linarith) ha).fragTol hp0 hp le_rfl
    ν hν
  exact (h2.trans (add_le_add (h L hL) hr)).trans (add_halves ε).le

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several raw magic
states in one block, Clifford + `T` words** (Gottesman, Theorems 10.4, 13.3 and 14.7 with
Sections 13.3–13.5 and 14.3). Let `S` have `k ≥ 1` logical qubits and distance at least `2 t + 1`,
`t ≥ 1`, and let `p` be at most `StabKit.shareThreshold S t a`. For every word over `H`, `T`, `T†`
and `CNOT` and every `ε > 0` there are a number `r` of rounds of distillation and a number of levels
from which on, for every placement of the qubits of the program at logical qubits of blocks of the
highest level in which the blocks of the raw magic states hold no other qubit and at most `a` raw
magic states each, of the same factory or of different ones, the simulation of the program by the
concatenation of `S` with itself has an outcome distribution within `ε` of the measurement
distribution of the word on `|0…0⟩`, for noise of rate at most `p` that acts on the blocks of the
faulty locations and an environment. -/
theorem threshold_tower_shared_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) {a : ℕ} (hp : p ≤ shareThreshold S t a)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Apart e isInj a →
      ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towPlace (wordSpec gl r) L e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  refine exists_level_tower_of_apart hk hd ht hp0 (hp.trans (min_le_left _ _))
    (y := 1 / 420) (by norm_num) (by norm_num) ?_ gl hε
  refine le_trans (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) a) (shareRate_le hp0 hp)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hp0

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several raw magic
states in one block, circuits over a finite gate set** (Gottesman, Theorems 10.4, 13.3 and 14.7
with Sections 13.3–13.5 and 14.3, Section 15.1.1 and Theorem 15.1): the statement of
`StabKit.threshold_tower_place_gateSet` for the placements and the threshold of
`StabKit.threshold_tower_shared_cliffordT`. -/
theorem threshold_tower_shared_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) {a : ℕ} (hp : p ≤ shareThreshold S t a)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Apart e isInj a →
      ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towPlace (wordSpec gl r) L e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_tower_shared_cliffordT hk hd ht hp0 hp gl (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL V _ _ e he I _ ν hν => hgl _ (h L hL V e he I ν hν)⟩

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several qubits of
the program in one block, Clifford + `T` words** (Gottesman, Theorems 10.4, 13.3 and 14.7 with
Sections 13.3–13.5 and 14.3). Let `S` have `k ≥ 1` logical qubits and distance at least `2 t + 1`,
`t ≥ 1`, and let `p` be at most `StabKit.towThreshold S t`. For every word over `H`, `T`, `T†` and
`CNOT` and every `ε > 0` there are a number `r` of rounds of distillation and a number of levels
from which on, for every placement of the qubits of the program at logical qubits of blocks of the
highest level in which the raw magic states are alone in their blocks, the simulation of the program
by the concatenation of `S` with itself has an outcome distribution within `ε` of the measurement
distribution of the word on `|0…0⟩`, for noise of rate at most `p` that acts on the blocks of the
faulty locations and an environment. -/
theorem threshold_tower_place_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) (gl : List (RGate κ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Alone e isInj →
      ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towPlace (wordSpec gl r) L e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨r, L₀, h⟩ := exists_level_tower_of_apart hk hd ht hp0 hp (a := 1) (by positivity)
    (injRate_tower_lt hk ht hp) (by rw [pow_one, pow_one]) gl hε
  exact ⟨r, L₀, fun L hL V _ _ e he => h L hL V e
    (he.apart fun i hi => ⟨_, blk_wordSpec_of_isInj gl r hi⟩)⟩

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several qubits of
the program in one block, circuits over a finite gate set** (Gottesman, Theorems 10.4, 13.3 and 14.7
with Sections 13.3–13.5 and 14.3, Section 15.1.1 and Theorem 15.1): under the hypotheses of
`StabKit.threshold_tower_place_cliffordT`, for every finite family of unitary gates, every circuit
`c` of gates of the family and every `ε > 0` there are a word over `H`, `T`, `T†` and `CNOT`, a
number of rounds and a number of levels from which on the simulation of the program of the word has
an outcome distribution within `ε` of the measurement distribution of `c` on `|0…0⟩`. -/
theorem threshold_tower_place_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Alone e isInj →
      ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towPlace (wordSpec gl r) L e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_tower_place_cliffordT hk hd ht hp0 hp gl (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL V _ _ e he I _ ν hν => hgl _ (h L hL V e he I ν hν)⟩

end StabKit

end HilbertMB
