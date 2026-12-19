/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.FactoryA
import FTQCSkel.FT.LineCP5.MagicTolerant
import FTQCLean.FT.Tower.BaconShor5InjectTower
import FTQCLean.FT.Tower.DistillLift
/-!
# Circuits with magic slots, and rounds of distillation feeding them

Gottesman, Section 13.4. A circuit of the universal class that consumes magic states is
described with its *slots*: input qubits that must hold `|Y⟩` or `|A⟩`, every other qubit being
prepared by the circuit. Since no Pauli correction exists in the class, a slot may hold
`Z^f |Y⟩` or `Z^f |A⟩`: the bases and the readout of the circuit are functions of the frame bits
`f` of its slots (`FCirc`). One round of distillation (`FCirc.distill`) puts a round
`BS5Fac.yProg` in front of every slot `|Y⟩` and a round `BS5Fac.aProg` in front of every slot
`|A⟩`, the frame bits of the old slots being read from the records of the rounds; the slots of
the new circuit are the inputs of the rounds. `FCirc.rounds r` iterates.

## Main definitions

* `BS5Fac.FCirc`, `FCirc.inVec`, `FCirc.WF`, `FCirc.toU` (the universal circuit on exact
  magic states).
* `FCirc.lawOn`, `FCirc.Tol 𝔅 P`: the outcome distribution is `P` when the slots outside a
  set `B` of `𝔅` hold their magic states with the frame bits told to the circuit, whatever the
  slots of `B` hold.
* `FCirc.distill`, `FCirc.rounds`, `FCirc.cells`, `FCirc.badR` (the slots of the consumer
  whose tree of rounds has more than one bad input at some round, recursively).

## Main statements

* `FCirc.Tol.distill` (**one round**): if the circuit tolerates the sets of bad slots of `𝔅`,
  the circuit with one round of distillation tolerates the sets of bad inputs for which the
  rounds with more than one bad input form a set of `𝔅`.
* `FCirc.Tol.rounds`: the same for `r` rounds.
* `FCirc.WF.distill`: a round keeps the circuit well formed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4.
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec bf)
open BS5Tower (UCirc cellBad)

set_option synthInstance.maxSize 1024

namespace BS5Fac

/-- **A circuit with magic slots**: qubits, a program of CSS locations with distinct labels,
slots `|Y⟩` and `|A⟩` on distinct qubits, and bases, time order and readout that depend on the
frame bits of the slots. -/
structure FCirc (Out : Type) where
  /-- The qubits. -/
  Q : Type
  /-- The labels of the locations. -/
  L : Type
  /-- The slots `|Y⟩`. -/
  Y : Type
  /-- The slots `|A⟩`. -/
  A : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  [fintypeY : Fintype Y]
  [decEqY : DecidableEq Y]
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  /-- The locations, in the order in which they act. -/
  prog : List (L × Op Q)
  /-- Distinct locations have distinct labels. -/
  nodup : (prog.map Prod.fst).Nodup
  /-- Every label is the label of a location. -/
  complete : ∀ l : L, l ∈ prog.map Prod.fst
  /-- The qubit of a slot. -/
  sq : Y ⊕ A → Q
  /-- Distinct slots are distinct qubits. -/
  sq_inj : Function.Injective sq
  /-- The bases, on the frame bits of the slots and the record. -/
  bas : (Y ⊕ A → Bool) → (L → Bool) → L → Bool
  /-- The time order of the decisions. -/
  rk : L → ℕ
  /-- The readout, on the frame bits of the slots and the record. -/
  ro : (Y ⊕ A → Bool) → (L → Bool) → Out

attribute [instance] FCirc.fintypeQ FCirc.decEqQ FCirc.fintypeL FCirc.decEqL FCirc.fintypeY
  FCirc.decEqY FCirc.fintypeA FCirc.decEqA

variable {Out : Type}

namespace FCirc

/-- The slots. -/
abbrev S (F : FCirc Out) : Type := F.Y ⊕ F.A

/-- The kind of a slot: `false` for `|Y⟩`, `true` for `|A⟩`. -/
def kind (F : FCirc Out) : F.S → Bool := Sum.elim (fun _ => false) fun _ => true

open Classical in
/-- **The input of a circuit with slots**: the vectors `w` on the slots, `|0⟩` elsewhere. -/
noncomputable def inVec (F : FCirc Out) (w : F.S → F2 → ℂ) (σ : F.Q → F2) : ℂ :=
  (∏ s, w s (σ (F.sq s))) * if ∀ q, q ∉ Set.range F.sq → σ q = 0 then 1 else 0

/-- The exact magic states, without frame. -/
noncomputable def w0 (F : FCirc Out) (s : F.S) : F2 → ℂ := magZ (F.kind s) false

/-- **A well-formed circuit with slots**: the program is in time order, the bases are causal,
and the first location on every qubit that is not a slot prepares it. -/
structure WF (F : FCirc Out) : Prop where
  sorted : F.prog.Pairwise fun x y => F.rk x.1 ≤ F.rk y.1
  causal : ∀ f r r' s, (∀ j, F.rk j < F.rk s → r j = r' j) → F.bas f r s = F.bas f r' s
  fresh : ∀ q, q ∉ Set.range F.sq → BS5Inj.FirstPrep F.prog q

/-- **The outcome distribution on the slot vectors `w`** with the frame bits `f` told to the
circuit: the sum of the squared norms of the branches with the outcome `x` (not normalized). -/
noncomputable def lawOn [DecidableEq Out] (F : FCirc Out) (f : F.S → Bool) (w : F.S → F2 → ℂ)
    (x : Out) : ℝ :=
  ∑ r : F.L → Bool, if F.ro f r = x then
    ∑ m : F.L → Bool, if qrec (F.bas f r) 0 F.prog m = r then
      ∑ σ, ‖(kprod (F.bas f r) 0 F.prog m *ᵥ F.inVec w) σ‖ ^ 2 else 0 else 0

/-- **The circuit tolerates the sets of bad slots of `𝔅`, with the outcome distribution `P`**:
when the slots outside a set `B` of `𝔅` hold their magic states with the frame bits `f` told to
the circuit, whatever the slots of `B` hold, the outcome distribution is `P` (times the squared
norm of the input). -/
def Tol [DecidableEq Out] (F : FCirc Out) (𝔅 : Finset F.S → Prop) (P : Out → ℝ) : Prop :=
  ∀ B, 𝔅 B → ∀ (f : F.S → Bool) (w : F.S → F2 → ℂ),
    (∀ s, s ∉ B → w s = magZ (F.kind s) (f s)) →
    ∀ x, F.lawOn f w x = P x * ∑ σ, ‖F.inVec w σ‖ ^ 2

/-- **The squared norm of the input** is the product over the slots of the squared norms of
their vectors. -/
theorem sum_norm_inVec_sq (F : FCirc Out) (w : F.S → F2 → ℂ) :
    ∑ σ, ‖F.inVec w σ‖ ^ 2 = ∏ s, ∑ a, ‖w s a‖ ^ 2 := by
  classical
  have hz : ∀ u : F.S → F2, ∀ q, q ∉ Set.range F.sq → Function.extend F.sq u 0 q = 0 :=
    fun u q hq => Function.extend_apply' _ _ _ fun ⟨s, hs⟩ => hq ⟨s, hs⟩
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine (Fintype.sum_of_injective (fun u => Function.extend F.sq u 0)
    (fun u u' h => funext fun s => by
      simpa [F.sq_inj.extend_apply] using congrFun h (F.sq s)) _ _ (fun σ hσ => ?_)
    fun u => ?_).symm
  · have hP : ¬ ∀ q, q ∉ Set.range F.sq → σ q = 0 := fun hP => hσ ⟨σ ∘ F.sq, funext fun q => by
      by_cases hq : q ∈ Set.range F.sq
      · obtain ⟨s, rfl⟩ := hq
        exact F.sq_inj.extend_apply _ _ _
      · change Function.extend F.sq (σ ∘ F.sq) 0 q = σ q
        rw [hz _ q hq, hP q hq]⟩
    rw [inVec, ite_eq_right hP, mul_zero, norm_zero, zero_pow two_ne_zero]
  · simp only [inVec, ite_eq_left (hz u), mul_one, norm_prod, Finset.prod_pow,
      F.sq_inj.extend_apply]

open scoped ComplexOrder in
/-- The input with exact magic states is a unit vector. -/
theorem isDensity_rho0 (F : FCirc Out) :
    MTower.IsDensity (vecMulVec (F.inVec F.w0) (star (F.inVec F.w0))) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  have h1 : ∀ s : F.S, ∑ a, ‖F.w0 s a‖ ^ 2 = 1 := fun s => by
    simp only [w0, magZ, bf, Bool.false_eq_true, ↓reduceIte, zero_mul, CSSTower.sg_zero,
      one_mul]
    split_ifs
    · exact MagicRealize.sum_norm_magA_sq
    · exact BS5Compile.sum_norm_magY_sq
  have h := F.sum_norm_inVec_sq F.w0
  rw [Finset.prod_eq_one fun s _ => h1 s] at h
  rw [trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  exact_mod_cast h

/-- **The universal circuit of a circuit with slots**, on exact magic states without frame. -/
noncomputable def toU (F : FCirc Out) (hF : F.WF) : UCirc Out where
  C :=
    { Q := F.Q
      L := F.L
      prog := F.prog
      nodup := F.nodup
      complete := F.complete
      basis := fun _ => false
      readout := F.ro fun _ => false }
  bas := F.bas fun _ => false
  rk := F.rk
  causal :=
    { sorted := hF.sorted
      bas := fun ρ ρ' s h => hF.causal _ ρ ρ' s h }
  ρ := vecMulVec (F.inVec F.w0) (star (F.inVec F.w0))
  hρ := F.isDensity_rho0

/-! ### One round of distillation -/

set_option maxRecDepth 10000 in
/-- The locations of a round `|Y⟩` have distinct labels. -/
theorem nodup_yProg : (yProg.map Prod.fst).Nodup := by decide

set_option maxRecDepth 10000 in
/-- The locations of a round `|A⟩` have distinct labels. -/
theorem nodup_aProg : (aProg.map Prod.fst).Nodup := by decide

/-- Every label of a round `|Y⟩` is the label of a location. -/
theorem mem_yProg_fst : ∀ l : YLoc, l ∈ yProg.map Prod.fst := by decide

set_option maxRecDepth 10000 in
/-- Every label of a round `|A⟩` is the label of a location. -/
theorem mem_aProg_fst : ∀ l : ALoc, l ∈ aProg.map Prod.fst := by decide

set_option maxRecDepth 10000 in
/-- The locations of a round `|A⟩` are in the order of their stages. -/
theorem sorted_aProg : aProg.Pairwise fun x y => aStage x.1 ≤ aStage y.1 := by decide

/-- The output and the code qubits of a round `|Y⟩` are prepared before they are used. -/
theorem firstPrep_yProg (n : YQ) (hn : n = none ∨ ∃ i, n = YQ.c i) :
    BS5Inj.FirstPrep yProg n := by
  refine BS5Inj.firstPrep_of_firstPrepB ?_
  rcases hn with rfl | ⟨i, rfl⟩
  · decide
  · revert i
    decide

/-- The output and the code qubits of a round `|A⟩` are prepared before they are used. -/
theorem firstPrep_aProg (n : AQ) (hn : n = none ∨ ∃ i, n = AQ.c i) :
    BS5Inj.FirstPrep aProg n := by
  refine BS5Inj.firstPrep_of_firstPrepB ?_
  rcases hn with rfl | ⟨i, rfl⟩
  · decide
  · revert i
    decide

/-- A stage is `0` or `1`. -/
theorem aStage_le_one (l : ALoc) : aStage l ≤ 1 := by
  cases l <;> simp [aStage]

section Distill

variable (F : FCirc Out)

/-- The qubits after a round: the old ones, and the code qubits and inputs of every round. -/
abbrev DQ : Type := F.Q ⊕ (F.Y × (Fin 7 ⊕ Fin 7) ⊕ F.A × (Fin 15 ⊕ Fin 15 ⊕ Fin 15))

/-- The labels after a round. -/
abbrev DL : Type := F.L ⊕ (F.Y × YLoc ⊕ F.A × ALoc)

/-- The slots `|Y⟩` after a round: the inputs of the rounds `|Y⟩` and the inputs `|Y⟩` of the
rounds `|A⟩`. -/
abbrev DY : Type := F.Y × Fin 7 ⊕ F.A × Fin 15

/-- The slots `|A⟩` after a round. -/
abbrev DA : Type := F.A × Fin 15

/-- The qubits of the round of the slot `y`: its output is the qubit of the slot. -/
def yEmb (y : F.Y) : YQ → F.DQ
  | none => .inl (F.sq (.inl y))
  | some n => .inr (.inl (y, n))

/-- The qubits of the round of the slot `a`. -/
def aEmb (a : F.A) : AQ → F.DQ
  | none => .inl (F.sq (.inr a))
  | some n => .inr (.inr (a, n))

theorem yEmb_injective (y : F.Y) : Function.Injective (F.yEmb y) := by
  rintro (_ | n) (_ | n') h <;> simp_all [yEmb]

theorem aEmb_injective (a : F.A) : Function.Injective (F.aEmb a) := by
  rintro (_ | n) (_ | n') h <;> simp_all [aEmb]

/-- The rounds, in the order in which they act. -/
noncomputable def blocks : List F.S :=
  (List.finRange (Fintype.card F.S)).map (Fintype.equivFin F.S).symm

/-- The program of the round of a slot. -/
def blockProg : F.S → List (F.DL × Op F.DQ)
  | .inl y => yProg.map fun x =>
      (.inr (.inl (y, x.1)), x.2.map (F.yEmb y) (F.yEmb_injective y))
  | .inr a => aProg.map fun x =>
      (.inr (.inr (a, x.1)), x.2.map (F.aEmb a) (F.aEmb_injective a))

/-- **The program after a round**: the rounds of all slots, then the old program. -/
noncomputable def dprog : List (F.DL × Op F.DQ) :=
  F.blocks.flatMap F.blockProg ++
    F.prog.map fun x => (.inl x.1, x.2.map Sum.inl Sum.inl_injective)

/-- The qubits of the slots after a round. -/
def dsq : F.DY ⊕ F.DA → F.DQ
  | .inl (.inl (y, i)) => .inr (.inl (y, .inr i))
  | .inl (.inr (a, i)) => .inr (.inr (a, .inr (.inr i)))
  | .inr (a, i) => .inr (.inr (a, .inr (.inl i)))

/-- The old slot behind a new slot. -/
def parD : F.DY ⊕ F.DA → F.S
  | .inl (.inl (y, _)) => .inl y
  | .inl (.inr (a, _)) => .inr a
  | .inr (a, _) => .inr a

/-- **The frame bits of the old slots**, from the frame bits of the new slots and the records
of the rounds. -/
def dfr (f : F.DY ⊕ F.DA → Bool) (r : F.DL → Bool) : F.S → Bool
  | .inl y => yFrame (fun i => f (.inl (.inl (y, i)))) fun l => r (.inr (.inl (y, l)))
  | .inr a => aFrame (fun i => f (.inr (a, i))) (fun i => f (.inl (.inr (a, i))))
      fun l => r (.inr (.inr (a, l)))

/-- The bases after a round: those of the rounds, and the old ones on the frame bits of the
outputs of the rounds. -/
def dbas (f : F.DY ⊕ F.DA → Bool) (r : F.DL → Bool) : F.DL → Bool
  | .inl l => F.bas (F.dfr f r) (fun l => r (.inl l)) l
  | .inr (.inl (_, l)) => yBas l
  | .inr (.inr (a, l)) => aBas (fun l' => r (.inr (.inr (a, l')))) l

/-- The time order after a round: the rounds one after the other, then the old locations. -/
noncomputable def drk : F.DL → ℕ
  | .inl l => F.rk l + 2 * Fintype.card F.S
  | .inr (.inl (y, _)) => 2 * (Fintype.equivFin F.S (.inl y)).val
  | .inr (.inr (a, l)) => 2 * (Fintype.equivFin F.S (.inr a)).val + aStage l

/-- Every slot has a round. -/
theorem mem_blocks (s : F.S) : s ∈ F.blocks :=
  List.mem_map.mpr ⟨Fintype.equivFin F.S s, List.mem_finRange _, by simp⟩

theorem nodup_blocks : F.blocks.Nodup :=
  (List.nodup_finRange _).map (Fintype.equivFin F.S).symm.injective

/-- The labels of the round of a slot are labels of rounds, owned by that slot. -/
theorem fst_mem_blockProg {s : F.S} {x : F.DL × Op F.DQ} (hx : x ∈ F.blockProg s) :
    ∃ r, x.1 = .inr r ∧ Sum.map Prod.fst Prod.fst r = s := by
  rcases s with y | a <;> simp only [blockProg, List.mem_map] at hx <;>
    obtain ⟨z, -, rfl⟩ := hx <;> exact ⟨_, rfl, rfl⟩

/-- The locations of the round of a slot have distinct labels. -/
theorem nodup_blockProg (s : F.S) : ((F.blockProg s).map Prod.fst).Nodup := by
  rcases s with y | a
  · simpa [blockProg, List.map_map, Function.comp_def] using
      nodup_yProg.map (f := fun l => (.inr (.inl (y, l)) : F.DL)) fun l l' h => by simpa using h
  · simpa [blockProg, List.map_map, Function.comp_def] using
      nodup_aProg.map (f := fun l => (.inr (.inr (a, l)) : F.DL)) fun l l' h => by simpa using h

/-- The locations after a round have distinct labels. -/
theorem nodup_dprog : (F.dprog.map Prod.fst).Nodup := by
  rw [dprog, List.map_append, List.nodup_append, List.map_flatMap]
  refine ⟨List.nodup_flatMap.mpr ⟨fun s _ => F.nodup_blockProg s,
    F.nodup_blocks.imp fun {a b} hab => List.disjoint_left.mpr fun {l} ha hb => hab ?_⟩,
    by simpa [List.map_map, Function.comp_def] using F.nodup.map Sum.inl_injective,
    fun l hl l' hl' he => ?_⟩
  · obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hl
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ F.blockProg s, x.1 = l := List.mem_map.mp hs
    obtain ⟨r, hr, -⟩ := F.fst_mem_blockProg hx
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hy₀
    rw [hr] at he
    exact Sum.inr_ne_inl he
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ F.blockProg a, x.1 = l := List.mem_map.mp ha
    obtain ⟨x', hx', hxx'⟩ : ∃ x' ∈ F.blockProg b, x'.1 = x.1 := List.mem_map.mp hb
    obtain ⟨r, hr, rfl⟩ := F.fst_mem_blockProg hx
    obtain ⟨r', hr', rfl⟩ := F.fst_mem_blockProg hx'
    rw [hr, hr', Sum.inr.injEq] at hxx'
    rw [hxx']

/-- Every label after a round is the label of a location. -/
theorem complete_dprog (l : F.DL) : l ∈ F.dprog.map Prod.fst := by
  rw [dprog, List.map_append, List.mem_append]
  rcases l with l | (⟨y, l⟩ | ⟨a, l⟩)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (F.complete l)
    exact .inr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_yProg_fst l)
    exact .inl (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨.inl y, F.mem_blocks _,
      List.mem_map.mpr ⟨x, hx, rfl⟩⟩, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_aProg_fst l)
    exact .inl (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨.inr a, F.mem_blocks _,
      List.mem_map.mpr ⟨x, hx, rfl⟩⟩, rfl⟩)

theorem dsq_injective : Function.Injective F.dsq := by
  rintro ((⟨y, i⟩ | ⟨a, i⟩) | ⟨a, i⟩) ((⟨y', i'⟩ | ⟨a', i'⟩) | ⟨a', i'⟩) h <;>
    simp_all [dsq]

/-- **One round of distillation in front of every slot** (Gottesman, Section 13.4): a round
`yProg` for every slot `|Y⟩`, a round `aProg` for every slot `|A⟩`, then the circuit, which
reads the frame bits of its slots from the records of the rounds. The slots of the new circuit
are the inputs of the rounds. -/
noncomputable def distill : FCirc Out where
  Q := F.DQ
  L := F.DL
  Y := F.DY
  A := F.DA
  prog := F.dprog
  nodup := F.nodup_dprog
  complete := F.complete_dprog
  sq := F.dsq
  sq_inj := F.dsq_injective
  bas := F.dbas
  rk := F.drk
  ro f r := F.ro (F.dfr f r) fun l => r (.inl l)

/-- **The round that a new slot feeds**: the old slot behind it. -/
noncomputable def par (s : (distill F).S) : F.S := F.parD s

/-- **The inputs of the round of a slot**: seven for a slot `|Y⟩`, thirty for a slot `|A⟩`. -/
noncomputable def cells (s : F.S) : Finset (distill F).S := univ.filter fun s' => F.par s' = s

theorem cells_disjoint (a b : F.S) (h : a ≠ b) : Disjoint (F.cells a) (F.cells b) := by
  refine Finset.disjoint_left.mpr fun s ha hb => h ?_
  rw [cells, mem_filter] at ha hb
  exact ha.2.symm.trans hb.2

/-- A round has at most thirty inputs. -/
theorem card_cells_le (s : F.S) : #(F.cells s) ≤ 30 := by
  rcases s with y | a
  · calc #(F.cells (.inl y))
        ≤ #((univ : Finset (Fin 7)).image fun i => (.inl (.inl (y, i)) : F.DY ⊕ F.DA)) :=
          card_le_card fun s hs => by
            obtain ⟨-, hs⟩ := mem_filter.mp hs
            rcases s with ((⟨y', i⟩ | ⟨a', i⟩) | ⟨a', i⟩) <;>
              simp only [par, parD, Sum.inl.injEq, reduceCtorEq] at hs
            subst hs
            exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
      _ ≤ 30 := card_image_le.trans (by simp)
  · calc #(F.cells (.inr a))
        ≤ #((univ : Finset (Fin 15 ⊕ Fin 15)).image
            (Sum.elim (fun i => .inl (.inr (a, i))) fun i => .inr (a, i) : _ → F.DY ⊕ F.DA)) :=
          card_le_card fun s hs => by
            obtain ⟨-, hs⟩ := mem_filter.mp hs
            rcases s with ((⟨y', i⟩ | ⟨a', i⟩) | ⟨a', i⟩) <;>
              simp only [par, parD, Sum.inr.injEq, reduceCtorEq] at hs <;> subst hs
            · exact mem_image.mpr ⟨.inl i, mem_univ _, rfl⟩
            · exact mem_image.mpr ⟨.inr i, mem_univ _, rfl⟩
      _ ≤ 30 := card_image_le.trans (by simp)

/-- The position of a slot in the order of the rounds. -/
noncomputable def idx (s : F.S) : ℕ := (Fintype.equivFin F.S s).val

theorem idx_lt (s : F.S) : F.idx s < Fintype.card F.S := (Fintype.equivFin F.S s).isLt

/-- The ranks of the round of a slot `s` lie in `[2 idx s, 2 idx s + 2)`. -/
theorem drk_mem_blockProg {s : F.S} {x : F.DL × Op F.DQ} (hx : x ∈ F.blockProg s) :
    F.idx s * 2 ≤ F.drk x.1 ∧ F.drk x.1 < (F.idx s + 1) * 2 := by
  rcases s with y | a <;> simp only [blockProg, List.mem_map] at hx <;>
    obtain ⟨⟨l, op⟩, -, rfl⟩ := hx
  · simp only [drk, idx]
    omega
  · have := aStage_le_one l
    simp only [drk, idx]
    omega

/-- The rounds are in the order of their ranks. -/
theorem sorted_rounds :
    (F.blocks.flatMap F.blockProg).Pairwise fun x y => F.drk x.1 ≤ F.drk y.1 := by
  refine DistillTower.pairwise_flatMap_blocks F.blocks F.blockProg (fun x => F.drk x.1) F.idx 2
    ?_ (fun s _ => ?_) fun s _ x hx => F.drk_mem_blockProg hx
  · rw [blocks, List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {i j} h => ?_
    simpa [idx] using h
  · rcases s with y | a <;> rw [blockProg, List.pairwise_map]
    · exact List.pairwise_of_forall fun _ _ => le_rfl
    · exact sorted_aProg.imp fun h => by simp only [drk]; omega

/-- A round acts on the qubits of its embedding: the output qubit of its slot, its own code
qubits and inputs. -/
theorem firstPrep_blockProg (s : F.S) {q : F.DQ} (hq : q ∉ Set.range F.dsq) :
    BS5Inj.FirstPrep (F.blockProg s) q := by
  rcases s with y | a
  · by_cases h : ∃ n, F.yEmb y n = q
    · obtain ⟨n, rfl⟩ := h
      refine BS5Inj.firstPrep_map (fun l => (.inr (.inl (y, l)) : F.DL)) _ _ _ _
        (firstPrep_yProg n ?_)
      rcases n with _ | (i | i)
      · exact .inl rfl
      · exact .inr ⟨i, rfl⟩
      · exact absurd ⟨.inl (.inl (y, i)), rfl⟩ hq
    · exact BS5Inj.firstPrep_map_notMem (fun l => (.inr (.inl (y, l)) : F.DL)) _ _ _
        fun n hn => h ⟨n, hn⟩
  · by_cases h : ∃ n, F.aEmb a n = q
    · obtain ⟨n, rfl⟩ := h
      refine BS5Inj.firstPrep_map (fun l => (.inr (.inr (a, l)) : F.DL)) _ _ _ _
        (firstPrep_aProg n ?_)
      rcases n with _ | (i | i | i)
      · exact .inl rfl
      · exact .inr ⟨i, rfl⟩
      · exact absurd ⟨.inr (a, i), rfl⟩ hq
      · exact absurd ⟨.inl (.inr (a, i)), rfl⟩ hq
    · exact BS5Inj.firstPrep_map_notMem (fun l => (.inr (.inr (a, l)) : F.DL)) _ _ _
        fun n hn => h ⟨n, hn⟩

/-- The output qubit of the slot `s` is prepared by its round. -/
theorem exists_mem_blockProg_sq (s : F.S) :
    ∃ x ∈ F.blockProg s, Sum.inl (F.sq s) ∈ x.2.supp := by
  rcases s with y | a
  · exact ⟨_, List.mem_map.mpr ⟨(.pO, .prep none), by simp [yProg], rfl⟩, by
      simp [Op.map, Op.supp, yEmb]⟩
  · exact ⟨_, List.mem_map.mpr ⟨(.pO, .prep none), by simp [aProg], rfl⟩, by
      simp [Op.map, Op.supp, aEmb]⟩

end Distill

/-- **A round keeps the circuit well formed.** -/
theorem WF.distill {F : FCirc Out} (hF : F.WF) : F.distill.WF where
  sorted := by
    change F.dprog.Pairwise fun x y => F.drk x.1 ≤ F.drk y.1
    rw [dprog, List.pairwise_append, List.pairwise_map]
    refine ⟨F.sorted_rounds, hF.sorted.imp fun h => by simp only [drk]; omega,
      fun x hx y hy => ?_⟩
    obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hx
    obtain ⟨y₀, -, rfl⟩ := List.mem_map.mp hy
    have h1 := (F.drk_mem_blockProg hs).2
    have h2 : (F.idx s + 1) * 2 ≤ 2 * Fintype.card F.S := by have := F.idx_lt s; omega
    change F.drk x.1 ≤ F.rk y₀.1 + 2 * Fintype.card F.S
    omega
  causal f r r' l h := by
    change F.dbas f r l = F.dbas f r' l
    replace h : ∀ j : F.DL, F.drk j < F.drk l → r j = r' j := h
    have hround : ∀ x, F.drk (.inr x) < 2 * Fintype.card F.S := by
      rintro (⟨y, l⟩ | ⟨a, l⟩)
      · have := F.idx_lt (.inl y)
        change 2 * F.idx (.inl y) < _
        omega
      · have := F.idx_lt (.inr a)
        have := aStage_le_one l
        change 2 * F.idx (.inr a) + aStage l < _
        omega
    rcases l with l | (⟨y, l⟩ | ⟨a, l⟩)
    · have hr : ∀ x, r (.inr x) = r' (.inr x) := fun x =>
        h _ ((hround x).trans_le (Nat.le_add_left _ _))
      have hd : F.dfr f r = F.dfr f r' := by
        funext s
        rcases s with y | a <;> simp only [dfr, hr]
      simp only [dbas, hd]
      exact hF.causal _ _ _ l fun j hj => h (.inl j) (Nat.add_lt_add_right hj _)
    · rfl
    · cases l <;> simp only [dbas, aBas]
      exact h _ (show 2 * F.idx (.inr a) + 0 < 2 * F.idx (.inr a) + 1 by omega)
  fresh q hq := by
    change BS5Inj.FirstPrep F.dprog q
    have hR : BS5Inj.FirstPrep (F.blocks.flatMap F.blockProg) q :=
      BS5Inj.firstPrep_flatMap _ _ fun s _ => F.firstPrep_blockProg s hq
    refine BS5Inj.firstPrep_append hR ?_
    rcases q with q | q
    · by_cases hq₀ : q ∈ Set.range F.sq
      · obtain ⟨s, rfl⟩ := hq₀
        obtain ⟨x, hx, hm⟩ := F.exists_mem_blockProg_sq s
        exact .inr ⟨x, List.mem_flatMap.mpr ⟨s, F.mem_blocks s, hx⟩, hm⟩
      · exact .inl (BS5Inj.firstPrep_map _ _ _ _ _ (hF.fresh q hq₀))
    · exact .inl (BS5Inj.firstPrep_map_notMem _ _ _ _ fun _ h => Sum.inl_ne_inr h)

-- SKEL unit=g15.lf_feed size=L route=kprod dprog = old ∘ rounds; yblock_spec, ablock_spec; ∑ norms
/-- **One round of distillation** (Gottesman, Section 13.4). If the circuit tolerates the sets
of bad slots of `𝔅`, then the circuit with one round of distillation tolerates every set `B'`
of bad inputs such that the rounds with more than one bad input form a set of `𝔅`: a round
with at most one bad input gives its magic state with the frame bit of its record, and the
rounds preserve the norm summed over their branches. -/
theorem Tol.distill [DecidableEq Out] {F : FCirc Out} {𝔅 : Finset F.S → Prop} {P : Out → ℝ}
    (h : F.Tol 𝔅 P) :
    F.distill.Tol (fun B' => 𝔅 (cellBad F.cells (fun _ => 1) B')) P := by
  sorry


/-! ### Rounds -/

/-- **`r` rounds of distillation** in front of the slots. -/
noncomputable def rounds : ℕ → FCirc Out → FCirc Out
  | 0, F => F
  | r + 1, F => rounds r F.distill

/-- **The bad slots of the consumer** for a set of bad raw inputs, after `r` rounds: the slots
whose round has more than one bad input, the inputs of a round being bad in the same sense
one round earlier. -/
noncomputable def badR : (r : ℕ) → (F : FCirc Out) → Finset (rounds r F).S → Finset F.S
  | 0, _, B => B
  | r + 1, F, B => cellBad F.cells (fun _ => 1) (badR r F.distill B)

theorem WF.rounds : ∀ (r : ℕ) {F : FCirc Out}, F.WF → (rounds r F).WF
  | 0, _, hF => hF
  | r + 1, _, hF => WF.rounds r hF.distill

/-- **`r` rounds of distillation**: if the circuit tolerates the sets of bad slots of `𝔅`, the
circuit with `r` rounds tolerates every set of bad raw inputs whose bad slots of the consumer
form a set of `𝔅`. -/
theorem Tol.rounds [DecidableEq Out] :
    ∀ (r : ℕ) {F : FCirc Out} {𝔅 : Finset F.S → Prop} {P : Out → ℝ},
      F.Tol 𝔅 P → (rounds r F).Tol (fun B => 𝔅 (badR r F B)) P
  | 0, _, _, _, h => h
  | r + 1, _, _, _, h => Tol.rounds r h.distill

end FCirc

end BS5Fac
