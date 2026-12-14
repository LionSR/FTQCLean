/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertLevelReduction
import FTQCLean.FT.ExRec.MultiBlock
import FTQCLean.Machine.Schedule

/-!
# Level reduction in Hilbert space for multi-block circuits with arbitrary gates

`FTQCLean.FT.ExRec.HilbertLevelReduction` proves Gottesman's Lemma 14.5, Theorem 14.2 and
Theorem 14.6 in Hilbert space for one-block circuits with arbitrary gates (Clifford and `T`). This
file extends them to circuits on several code blocks, with a persistent environment per block.

## The problem

In `FT(C)` the EC gadget of a link runs right after the gadget producing the link. Procedure 14.1
assigns it to the piece of its *consumer* when the consumer is bad, and the proof of Lemma 14.5
replaces the pieces of `FT(C)` by the locations of `C` in the order of `C`. With several blocks the
pieces are not contiguous in time: the EC gadget of a link of block `b` runs before the locations
of other blocks scheduled between its producer and its consumer. With one persistent environment
shared by all blocks the environment actions do not commute and the replacement is not justified;
Lemma 14.5 as stated in the book does not address this ordering.

## The model

* **The circuit `C`** is a `HilbertStrip.StripCircuit`: locations `0` (preparation of all blocks),
  `1, …, n` (gates, arbitrary isometries on the logical register `L`, for instance `CNOT` and `T`),
  `n + 1` (measurement of all blocks).
* **The block structure** (`HilbertMB.Layout`): a wiring of the locations by links
  (`DagExRec.Wiring`, ranks = time steps), the blocks `blk j` of each location and the block
  `lblk k` of each link; a link leaves a location acting on its block and enters the next one
  (`lblk_between`), and the links leaving one location are on different blocks. `Layout.ofBlocks`
  builds it from the blocks of the locations.
* **`FT(C)`** (`HilbertMB.MBSim`): the physical system is the register `∀ b, Xb b`, where `Xb b`
  holds the qubits of block `b` **and the persistent environment of block `b`**; a unitary
  \*-decoder to `L × R`; at time `j` the gadget of `j` and then the EC gadgets of the links leaving
  `j` (`MBSim.Realization.ftState`). A gadget acts on its blocks and their environments only, an
  EC gadget on its block (`supp_of_admGad`, `supp_of_admEC`, operators `ManyBody.IsSupportedOn` the
  blocks); within these constraints the maps at faulty locations are arbitrary
  (trace-preserving, completely positive).
* **Correctness of good exRecs** (`MBSim.Correct`, the hypothesis, Theorem 14.1 in Hilbert space):
  for a good exRec of `j`, every input link `k` has a Hermitian filter `Q k` on its block absorbed
  by its EC gadget, states in the range of all `Q k` decode into the range of `1 ⊗ Pf`, and the
  rectangle acts on such decoded inputs as `C.gate j` times an operator on `R`.

## The argument

The EC gadgets of disjoint blocks commute, as do an EC gadget and a gadget not acting on its block
(`HilbertMB.commute_chan_of_disjoint`, from `ManyBody.IsSupportedOn.commute_of_disjoint`).
`MBSim.Realization.ftState_eq` (**the reordering**) proves that after `v` time steps the state of
`FT(C)` is the state of the simulation by pieces (`simState`: the pieces of Procedure 14.1 in the
order of `C`) followed by the EC gadgets of the *pending* links, those already run in `FT(C)` but
belonging to the piece of a later bad location. The state before a good location is filtered by
the filters of its leading EC gadgets (`simState_filter`: the pieces in between act on other
blocks). Then the one-block argument applies location by location (`HilbertStrip.goodFam_spec`).

## Main statements

* `HilbertMB.MBSim.Realization.ftState_eq`: the reordering of `FT(C)` into pieces.
* `HilbertMB.MBSim.Realization.simReal`, `HilbertMB.MBSim.Realization.simReal_out`
  (**Lemma 14.5 for multi-block circuits**): every realization of the noisy multi-block `FT(C)`
  has the outcome distribution of a realization of `C` confined to the bad locations.
* `HilbertMB.MBSim.Realization.out_eq_ideal` (**Theorem 14.2**).
* `HilbertMB.MBSim.ftNoisy`, `HilbertMB.MBSim.levelReduction`,
  `HilbertMB.MBSim.exists_reduced_noise` (**Theorem 14.6**, eq. (14.42)),
  `HilbertMB.MBSim.levelReduces_count` (eq. (14.49)), `HilbertMB.MBSim.statDist_out_le` (one
  level of the threshold theorem, eq. (14.59)).
* `HilbertMB.BareMB.bareSim_correct`, `HilbertMB.Example.tCnot_levelReduces`: the hypotheses are
  met by the bare simulation of every block-local circuit, in particular of a two-block circuit
  with a `T` gate and a `CNOT`; `HilbertMB.BareMB.idealRealization`: realizations exist.

## Explicit hypotheses

* One persistent environment per block (the support conditions of `MBSim`); a shared environment
  touched by every gadget is not covered (see above).
* `MBSim.Correct`, Theorem 14.1 for the multi-block exRecs, is a hypothesis. For one block and a
  stabilizer code it follows from the gadget properties (`FTQCLean.FT.ExRec.HilbertCodeSim`); a
  two-block `CNOT` exRec in Hilbert space with per-block decoders is not constructed here, so the
  only multi-block instance is the bare simulation (`t = 0`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2–14.8, Theorem 14.1, Section 14.4.1, Procedure 14.1,
Lemma 14.5 (p. 266), Theorem 14.2 (p. 253), Theorem 14.6 (p. 267), eqs. (14.42), (14.49), (14.59).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder Function

namespace HilbertStrip

namespace KFam

/-! ### Channels as linear maps, supports, and products of lists of maps -/

section Chan

variable {X : Type} [Fintype X]

theorem app_smul (F : KFam X) (c : ℂ) (ρ : Matrix X X ℂ) : F.app (c • ρ) = c • F.app ρ := by
  simp only [app, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- The map `ρ ↦ ∑ K ρ K†` as a linear map; composition of maps is multiplication. -/
def chan (F : KFam X) : Module.End ℂ (Matrix X X ℂ) where
  toFun := F.app
  map_add' := F.app_add
  map_smul' := F.app_smul

theorem chan_apply (F : KFam X) (ρ : Matrix X X ℂ) : F.chan ρ = F.app ρ :=
  rfl

theorem chan_comp (F G : KFam X) : (F.comp G).chan = F.chan * G.chan :=
  LinearMap.ext (app_comp F G)

theorem chan_one [DecidableEq X] : (one : KFam X).chan = 1 :=
  LinearMap.ext app_one

/-- **Maps with commuting Kraus operators commute.** -/
theorem commute_chan {F G : KFam X} (h : ∀ a b, F.op a * G.op b = G.op b * F.op a) :
    Commute F.chan G.chan := by
  refine LinearMap.ext fun ρ => ?_
  change F.app (G.app ρ) = G.app (F.app ρ)
  simp only [KFam.app, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have h' : (G.op b)ᴴ * (F.op a)ᴴ = (F.op a)ᴴ * (G.op b)ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, h]
  calc F.op a * (G.op b * ρ * (G.op b)ᴴ) * (F.op a)ᴴ =
      (F.op a * G.op b) * ρ * ((G.op b)ᴴ * (F.op a)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (G.op b * F.op a) * ρ * ((F.op a)ᴴ * (G.op b)ᴴ) := by rw [h a b, h']
    _ = G.op b * (F.op a * ρ * (F.op a)ᴴ) * (G.op b)ᴴ := by simp only [Matrix.mul_assoc]

variable [DecidableEq X]

/-- The composition of a list of maps, the head applied last. -/
def listComp : List (KFam X) → KFam X
  | [] => one
  | F :: L => F.comp (listComp L)

theorem chan_listComp (L : List (KFam X)) : (listComp L).chan = (L.map chan).prod := by
  induction L with
  | nil => exact chan_one
  | cons F L ih => rw [listComp, chan_comp, ih, List.map_cons, List.prod_cons]

theorem isTP_listComp {L : List (KFam X)} (h : ∀ F ∈ L, F.IsTP) : (listComp L).IsTP := by
  induction L with
  | nil => exact isTP_one
  | cons F L ih =>
    exact (h F List.mem_cons_self).comp (ih fun G hG => h G (List.mem_cons_of_mem _ hG))

/-- A property of operators closed under products and containing `1` holds for the Kraus
operators of a composition of a list of maps whose Kraus operators have it. -/
theorem listComp_op_induction (p : Matrix X X ℂ → Prop) (h1 : p 1)
    (hmul : ∀ A B, p A → p B → p (A * B)) {L : List (KFam X)}
    (h : ∀ F ∈ L, ∀ a, p (F.op a)) (a : (listComp L).idx) : p ((listComp L).op a) := by
  induction L with
  | nil => exact h1
  | cons F L ih =>
    exact hmul _ _ (h F List.mem_cons_self a.2)
      (ih (fun G hG => h G (List.mem_cons_of_mem _ hG)) a.1)

end Chan

end KFam

end HilbertStrip

namespace HilbertMB

open HilbertStrip

/-! ### Operators supported on code blocks -/

section Support

variable {B : Type} {Xb : B → Type}

/-- The Kraus operators of a map on the register `∀ b, Xb b` act only on the blocks of `S`
(the identity on the other blocks and their environments). -/
def SuppOn (F : KFam (∀ b, Xb b)) (S : Finset B) : Prop :=
  ∀ a, ManyBody.IsSupportedOn (F.op a) S

theorem SuppOn.mono {F : KFam (∀ b, Xb b)} {S T : Finset B} (h : SuppOn F S) (hST : S ⊆ T) :
    SuppOn F T :=
  fun a => (h a).mono hST

theorem SuppOn.comp [Fintype B] [DecidableEq B] [∀ b, Fintype (Xb b)]
    {F G : KFam (∀ b, Xb b)} {S : Finset B} (hF : SuppOn F S)
    (hG : SuppOn G S) : SuppOn (F.comp G) S :=
  fun a => (hF a.2).mul (hG a.1)

theorem suppOn_one [Fintype B] [∀ b, DecidableEq (Xb b)] (S : Finset B) :
    SuppOn (KFam.one : KFam (∀ b, Xb b)) S :=
  fun _ => ManyBody.isSupportedOn_one S

theorem suppOn_listComp [Fintype B] [DecidableEq B] [∀ b, Fintype (Xb b)]
    [∀ b, DecidableEq (Xb b)] {L : List (KFam (∀ b, Xb b))} {S : Finset B}
    (h : ∀ F ∈ L, SuppOn F S) : SuppOn (KFam.listComp L) S :=
  KFam.listComp_op_induction (fun A => ManyBody.IsSupportedOn A S) (ManyBody.isSupportedOn_one S)
    (fun _ _ hA hB => hA.mul hB) h

/-- **Maps on disjoint sets of blocks commute** (the environment actions of exRecs on disjoint
blocks commute when every block carries its own environment). -/
theorem commute_chan_of_disjoint [Fintype B] [DecidableEq B] [∀ b, Fintype (Xb b)]
    {F G : KFam (∀ b, Xb b)} {S T : Finset B} (hF : SuppOn F S)
    (hG : SuppOn G T) (hST : Disjoint S T) : Commute F.chan G.chan :=
  KFam.commute_chan fun a b => (hF a).commute_of_disjoint (hG b) hST

end Support

/-! ### The block structure of a circuit -/

/-- **The block structure of a circuit `C` with locations `0, …, n + 1` in time order**
(locations of `HilbertStrip.StripCircuit`): a wiring of its locations by links (pieces of the wires
of the code blocks between two consecutive locations acting on the block, `DagExRec.Wiring`), the
set of blocks `blk j` each location acts on, and the block `lblk k` of each link. A link leaves a
location acting on its block, enters the next location acting on its block, and two links leaving
the same location lie on different blocks. -/
structure Layout (n : ℕ) (B Lk : Type) where
  /-- The wiring of the locations by links. -/
  W : DagExRec.Wiring (Fin (n + 2)) Lk
  /-- The rank of a location is its time step. -/
  rk_eq : ∀ j, W.rk j = j.val
  /-- The blocks each location acts on. -/
  blk : Fin (n + 2) → Finset B
  /-- The block of each link. -/
  lblk : Lk → B
  lblk_prod : ∀ k, lblk k ∈ blk (W.prod k)
  lblk_cons : ∀ k, lblk k ∈ blk (W.cons k)
  /-- No location strictly between the producer and the consumer of a link acts on its block. -/
  lblk_between : ∀ k (j : Fin (n + 2)), (W.prod k).val < j.val → j.val < (W.cons k).val →
    lblk k ∉ blk j
  lblk_inj : ∀ k k', W.prod k = W.prod k' → lblk k = lblk k' → k = k'

namespace Layout

variable {n : ℕ} {B Lk : Type} (Λ : Layout n B Lk)

theorem prod_lt_cons (k : Lk) : (Λ.W.prod k).val < (Λ.W.cons k).val := by
  have := Λ.W.rk_lt k
  rwa [Λ.rk_eq, Λ.rk_eq] at this

/-- The link `k` is live at the time `v`: produced before `v` and consumed at `v` or later. -/
def Live (v : ℕ) (k : Lk) : Prop :=
  (Λ.W.prod k).val < v ∧ v ≤ (Λ.W.cons k).val

instance (v : ℕ) : DecidablePred (Λ.Live v) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Links live at the same time lie on different blocks.** -/
theorem lblk_ne_of_live {v : ℕ} {k k' : Lk} (hk : Λ.Live v k) (hk' : Λ.Live v k')
    (hne : k ≠ k') : Λ.lblk k ≠ Λ.lblk k' := by
  intro heq
  rcases lt_trichotomy (Λ.W.prod k).val (Λ.W.prod k').val with h | h | h
  · exact Λ.lblk_between k (Λ.W.prod k') h (by have := hk'.1; have := hk.2; omega)
      (heq ▸ Λ.lblk_prod k')
  · exact hne (Λ.lblk_inj k k' (Fin.ext h) heq)
  · exact Λ.lblk_between k' (Λ.W.prod k) h (by have := hk.1; have := hk'.2; omega)
      (heq.symm ▸ Λ.lblk_prod k)

theorem live_of_prod_eq {k : Lk} {j : Fin (n + 2)} (h : Λ.W.prod k = j) :
    Λ.Live (j.val + 1) k :=
  ⟨by rw [h]; omega, by have := Λ.prod_lt_cons k; rw [h] at this; omega⟩

theorem live_of_cons_eq {k : Lk} {j : Fin (n + 2)} (h : Λ.W.cons k = j) : Λ.Live j.val k :=
  ⟨by have := Λ.prod_lt_cons k; rw [h] at this; omega, by rw [h]⟩

end Layout

/-- The locations of `FT(C)`: the locations `a : Le` of the EC gadget of every link and the
locations `a : Lg` of the gadget of every location of `C` (`DagExRec.Site`). -/
abbrev Site (n : ℕ) (Lk Le Lg : Type) : Type :=
  DagExRec.Site (Loc := Fin (n + 2)) Lk Le fun _ => Lg

section Faults

variable {n : ℕ} {Lk Le Lg : Type} [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- The faulty locations of the EC gadget of the link `k`, for the fault path `Φ`. -/
def ecFaults (Φ : Finset (Site n Lk Le Lg)) (k : Lk) : Finset Le :=
  univ.filter fun a => DagExRec.Site.ec k a ∈ Φ

/-- The faulty locations of the gadget of the location `j`, for the fault path `Φ`. -/
def gadFaults (Φ : Finset (Site n Lk Le Lg)) (j : Fin (n + 2)) : Finset Lg :=
  univ.filter fun a => DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ Φ

end Faults

/-! ### Multi-block fault-tolerant simulations in Hilbert space -/

/-- **A multi-block fault-tolerant simulation in Hilbert space** of the circuit `C` with the block
structure `Λ` (Definitions 10.5, 10.6). The physical system is the register `∀ b, Xb b`: each
block `b` carries its physical qubits *and its own persistent environment* (`Xb b`). The
\*-decoder `dec` is a unitary to the logical register `L` of `C` times a register `R` (the
syndromes and the environments). The EC gadget of each link and the gadget of each location are
completely positive maps whose admissible values for a given set of faulty locations are `admEC`,
`admGad`; they are trace preserving and act only on the blocks they touch (and their
environments): `supp_of_admEC`, `supp_of_admGad`. -/
structure MBSim {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : StripCircuit n L Out)
    {B Lk : Type} (Λ : Layout n B Lk) (Xb : B → Type) [Fintype B] [DecidableEq B]
    [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] (R Le Lg : Type) [Fintype R]
    [DecidableEq R] where
  /-- The \*-decoder. -/
  dec : Matrix (L × R) (∀ b, Xb b) ℂ
  dec_isometry : decᴴ * dec = 1
  dec_unitary : dec * decᴴ = 1
  /-- The physical initial state, with the initial states of the environments. -/
  initState : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ
  /-- The decoded initial state of the syndromes and the environments. -/
  initEnv : Matrix R R ℂ
  initEnv_psd : initEnv.PosSemidef
  initEnv_trace : initEnv.trace = 1
  dec_initState : dec * initState * decᴴ = vecMulVec C.input (star C.input) ⊗ₖ initEnv
  /-- The maps the EC gadget of a link can be, given its faulty locations. -/
  admEC : Lk → Finset Le → KFam (∀ b, Xb b) → Prop
  /-- The maps the gadget of a location can be, given its faulty locations. -/
  admGad : Fin (n + 2) → Finset Lg → KFam (∀ b, Xb b) → Prop
  isTP_of_admEC : ∀ k F K, admEC k F K → K.IsTP
  isTP_of_admGad : ∀ j F K, admGad j F K → K.IsTP
  /-- An EC gadget acts on its block and the environment of its block only. -/
  supp_of_admEC : ∀ k F K, admEC k F K → SuppOn K {Λ.lblk k}
  /-- A gadget acts on its blocks and their environments only. -/
  supp_of_admGad : ∀ j F K, admGad j F K → SuppOn K (Λ.blk j)

namespace MBSim

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  (P : MBSim C Λ Xb R Le Lg)

/-- **A realization of the noisy `FT(C)` confined to the fault path `Φ`**: a map for the EC gadget
of every link and for the gadget of every location, each admissible for its faulty locations. -/
structure Realization (Φ : Finset (Site n Lk Le Lg)) where
  /-- The map of the EC gadget of each link. -/
  ec : Lk → KFam (∀ b, Xb b)
  /-- The map of the gadget of each location. -/
  gad : Fin (n + 2) → KFam (∀ b, Xb b)
  ec_adm : ∀ k, P.admEC k (ecFaults Φ k) (ec k)
  gad_adm : ∀ j, P.admGad j (gadFaults Φ j) (gad j)

variable {P}

namespace Realization

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ)

/-- The channel of the EC gadget of the link `k`. -/
def ecc (k : Lk) : Module.End ℂ (Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ) :=
  (r.ec k).chan

theorem ec_supp (k : Lk) : SuppOn (r.ec k) {Λ.lblk k} :=
  P.supp_of_admEC _ _ _ (r.ec_adm k)

theorem gad_supp (j : Fin (n + 2)) : SuppOn (r.gad j) (Λ.blk j) :=
  P.supp_of_admGad _ _ _ (r.gad_adm j)

theorem ec_tp (k : Lk) : (r.ec k).IsTP :=
  P.isTP_of_admEC _ _ _ (r.ec_adm k)

theorem gad_tp (j : Fin (n + 2)) : (r.gad j).IsTP :=
  P.isTP_of_admGad _ _ _ (r.gad_adm j)

/-- EC gadgets on different blocks commute. -/
theorem commute_ecc {k k' : Lk} (h : Λ.lblk k ≠ Λ.lblk k') : Commute (r.ecc k) (r.ecc k') :=
  commute_chan_of_disjoint (r.ec_supp k) (r.ec_supp k') (Finset.disjoint_singleton.2 h)

/-- An EC gadget commutes with the gadget of a location not acting on its block. -/
theorem commute_ecc_gad {k : Lk} {j : Fin (n + 2)} (h : Λ.lblk k ∉ Λ.blk j) :
    Commute (r.ecc k) (r.gad j).chan :=
  commute_chan_of_disjoint (r.ec_supp k) (r.gad_supp j) (Finset.disjoint_singleton_left.2 h)

/-- The EC gadgets of the links of `s` commute pairwise. -/
def Comm (s : Finset Lk) : Prop :=
  (s : Set Lk).Pairwise (Commute on r.ecc)

theorem comm_of_live {s : Finset Lk} {v : ℕ} (hs : ∀ k ∈ s, Λ.Live v k) : r.Comm s :=
  fun k hk k' hk' hne => r.commute_ecc (Λ.lblk_ne_of_live (hs k hk) (hs k' hk') hne)

open Classical in
/-- **The product of the EC gadgets of a set of links** (pairwise commuting; the identity
otherwise, a case that does not occur below). -/
noncomputable def ecP (s : Finset Lk) : Module.End ℂ (Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ) :=
  if h : r.Comm s then s.noncommProd r.ecc h else 1

theorem ecP_eq {s : Finset Lk} (h : r.Comm s) : r.ecP s = s.noncommProd r.ecc h := by
  rw [ecP, dite_eq_left h]

theorem ecP_empty : r.ecP ∅ = 1 := by
  rw [r.ecP_eq (by simp [Comm]), Finset.noncommProd_empty]

theorem ecP_union {s t : Finset Lk} (hst : Disjoint s t) (h : r.Comm (s ∪ t)) :
    r.ecP (s ∪ t) = r.ecP s * r.ecP t := by
  rw [r.ecP_eq h, r.ecP_eq (h.mono (by simp)), r.ecP_eq (h.mono (by simp))]
  exact Finset.noncommProd_union_of_disjoint hst _ h

theorem commute_ecP {s : Finset Lk} {y : Module.End ℂ (Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ)}
    (hy : ∀ k ∈ s, Commute y (r.ecc k)) : Commute y (r.ecP s) := by
  by_cases h : r.Comm s
  · rw [r.ecP_eq h]
    exact Finset.noncommProd_commute _ _ _ _ hy
  · rw [ecP, dite_eq_right h]
    exact Commute.one_right y

theorem commute_ecP_ecP {s t : Finset Lk} (h : ∀ k ∈ s, ∀ k' ∈ t, Λ.lblk k ≠ Λ.lblk k') :
    Commute (r.ecP s) (r.ecP t) :=
  r.commute_ecP fun k' hk' =>
    (r.commute_ecP fun k hk => r.commute_ecc (h k hk k' hk').symm).symm

/-- The composition of the EC gadgets of the links of `s` as one map (in the order of
`Finset.toList`). -/
noncomputable def listK (s : Finset Lk) : KFam (∀ b, Xb b) :=
  KFam.listComp (s.toList.map r.ec)

theorem chan_listK {s : Finset Lk} (h : r.Comm s) : (r.listK s).chan = r.ecP s := by
  rw [listK, KFam.chan_listComp, r.ecP_eq h, List.map_map]
  change (s.toList.map r.ecc).prod = _
  have e1 : (s.toList.map r.ecc).prod = s.toList.toFinset.noncommProd r.ecc
      (by rw [Finset.toList_toFinset]; exact h) :=
    (Finset.noncommProd_toFinset _ _ _ (Finset.nodup_toList s)).symm
  rw [e1]
  exact Finset.noncommProd_congr (Finset.toList_toFinset s) (fun _ _ => rfl) _

theorem isTP_listK (s : Finset Lk) : (r.listK s).IsTP :=
  KFam.isTP_listComp fun F hF => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hF
    exact r.ec_tp k

theorem suppOn_listK {s : Finset Lk} {S : Finset B} (h : ∀ k ∈ s, Λ.lblk k ∈ S) :
    SuppOn (r.listK s) S :=
  suppOn_listComp fun F hF => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hF
    exact (r.ec_supp k).mono (Finset.singleton_subset_iff.2 (h k (Finset.mem_toList.1 hk)))

/-- **A filter absorbed by one EC gadget and commuting with the others is absorbed by their
composition.** -/
theorem absorb_listComp (Q : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ) (k : Lk)
    (hQ : ∀ a, Q * (r.ec k).op a = (r.ec k).op a) :
    ∀ (l : List Lk), k ∈ l → (∀ k' ∈ l, k' ≠ k → ∀ b, Q * (r.ec k').op b = (r.ec k').op b * Q) →
      ∀ a, Q * (KFam.listComp (l.map r.ec)).op a = (KFam.listComp (l.map r.ec)).op a
  | [], hk, _, _ => absurd hk List.not_mem_nil
  | k₀ :: l, hk, hc, a => by
    change Q * ((r.ec k₀).op a.2 * (KFam.listComp (l.map r.ec)).op a.1) =
      (r.ec k₀).op a.2 * (KFam.listComp (l.map r.ec)).op a.1
    by_cases h : k₀ = k
    · subst h
      rw [← Matrix.mul_assoc, hQ]
    · have hk' : k ∈ l := (List.mem_cons.1 hk).resolve_left (Ne.symm h)
      rw [← Matrix.mul_assoc, hc k₀ List.mem_cons_self h, Matrix.mul_assoc,
        absorb_listComp Q k hQ l hk' (fun k' hk' => hc k' (List.mem_cons_of_mem _ hk')) a.1]

end Realization

/-! ### The noisy `FT(C)` -/

variable [Fintype Lk]

/-- The links leaving `v` whose consumer is not in `Bs`: they belong to the piece of `v`. -/
def trailL (Λ : Layout n B Lk) (Bs : Finset (Fin (n + 2))) (v : Fin (n + 2)) : Finset Lk :=
  univ.filter fun k => Λ.W.prod k = v ∧ Λ.W.cons k ∉ Bs

/-- The links leaving `v` whose consumer is in `Bs`: they belong to the piece of their
consumer. -/
def badOutL (Λ : Layout n B Lk) (Bs : Finset (Fin (n + 2))) (v : Fin (n + 2)) : Finset Lk :=
  univ.filter fun k => Λ.W.prod k = v ∧ Λ.W.cons k ∈ Bs

/-- The links entering `v`. -/
def leadL (Λ : Layout n B Lk) (v : Fin (n + 2)) : Finset Lk :=
  univ.filter fun k => Λ.W.cons k = v

/-- The links live at the time `v` whose consumer is in `Bs`: in `FT(C)` their EC gadget has
already acted, in the simulation it has not. -/
def pendL (Λ : Layout n B Lk) (Bs : Finset (Fin (n + 2))) (v : ℕ) : Finset Lk :=
  univ.filter fun k => Λ.Live v k ∧ Λ.W.cons k ∈ Bs

omit [Fintype B] [DecidableEq B] [DecidableEq Lk] in
theorem pendL_last (Λ : Layout n B Lk) (Bs : Finset (Fin (n + 2))) : pendL Λ Bs (n + 2) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun k hk => by
    have := (Finset.mem_filter.1 hk).2.1.2
    have := (Λ.W.cons k).isLt
    omega

/-- The links leaving the location `j`. -/
def outL (Λ : Layout n B Lk) (j : Fin (n + 2)) : Finset Lk :=
  univ.filter fun k => Λ.W.prod k = j

namespace Realization

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ)

/-- **The state of `FT(C)` after its first `v` time steps**: at the step `v` the gadget of the
location `v`, then the EC gadgets of the links leaving it (on different blocks, in any order). -/
noncomputable def ftState : ℕ → Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ
  | 0 => P.initState
  | v + 1 => if h : v < n + 2 then
      r.ecP (outL Λ ⟨v, h⟩) ((r.gad ⟨v, h⟩).chan (ftState v)) else ftState v

/-- **The outcome distribution of the noisy `FT(C)`**: the logical readout of the final state after
the \*-decoder. -/
noncomputable def out [DecidableEq Out] (o : Out) : ℝ :=
  C.readout (P.dec * r.ftState (n + 2) * P.decᴴ) o

/-! #### The pieces of `FT(C)` assigned to the locations of `C` (Procedure 14.1) -/

variable (Bs : Finset (Fin (n + 2)))

/-- **The piece of `FT(C)` assigned to the location `v`** (Procedure 14.1 and the proof of
Lemma 14.5): its gadget, the EC gadgets of its input links if `v ∈ Bs` (bad), and the EC gadgets
of its output links whose consumer is not in `Bs`. -/
noncomputable def pieceK (v : Fin (n + 2)) : KFam (∀ b, Xb b) :=
  if v ∈ Bs then (r.listK (trailL Λ Bs v)).comp ((r.gad v).comp (r.listK (leadL Λ v)))
  else (r.listK (trailL Λ Bs v)).comp (r.gad v)

/-- The state of the simulation after the pieces of the first `v` locations. -/
noncomputable def simState : ℕ → Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ
  | 0 => P.initState
  | v + 1 => if h : v < n + 2 then (r.pieceK Bs ⟨v, h⟩).app (simState v) else simState v

theorem isTP_pieceK (v : Fin (n + 2)) : (r.pieceK Bs v).IsTP := by
  unfold pieceK
  split_ifs
  · exact (r.isTP_listK _).comp ((r.gad_tp v).comp (r.isTP_listK _))
  · exact (r.isTP_listK _).comp (r.gad_tp v)

/-- **The piece of a location acts on its blocks only.** -/
theorem suppOn_pieceK (v : Fin (n + 2)) : SuppOn (r.pieceK Bs v) (Λ.blk v) := by
  have ht : SuppOn (r.listK (trailL Λ Bs v)) (Λ.blk v) := r.suppOn_listK fun k hk => by
    have := (Finset.mem_filter.1 hk).2.1
    rw [← this]
    exact Λ.lblk_prod k
  unfold pieceK
  split_ifs
  · refine ht.comp ((r.gad_supp v).comp (r.suppOn_listK fun k hk => ?_))
    have := (Finset.mem_filter.1 hk).2
    rw [← this]
    exact Λ.lblk_cons k
  · exact ht.comp (r.gad_supp v)

/-- **Reordering `FT(C)` into the pieces of the locations of `C`** (the commutation argument
missing from the proof of Lemma 14.5 for several blocks). After `v` time steps, the state of
`FT(C)` is the state of the simulation followed by the EC gadgets of the pending links: those
already executed in `FT(C)` but assigned to the piece of a later location in `Bs`. The EC gadget
of such a link is moved forward past the gadgets and EC gadgets of the time steps in between, which
act on other blocks; with a persistent environment per block they commute. -/
theorem ftState_eq : ∀ v, v ≤ n + 2 → r.ftState v = r.ecP (pendL Λ Bs v) (r.simState Bs v)
  | 0, _ => by
    have h0 : pendL Λ Bs 0 = ∅ :=
      Finset.eq_empty_of_forall_notMem fun k hk => by
        simp [pendL, Layout.Live] at hk
    rw [h0, r.ecP_empty]
    rfl
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    set j : Fin (n + 2) := ⟨v, hlt⟩
    have ih := ftState_eq v (by omega)
    -- the sets of links
    set mid : Finset Lk := univ.filter fun k => Λ.Live v k ∧ v < (Λ.W.cons k).val ∧
      Λ.W.cons k ∈ Bs
    set ld : Finset Lk := if j ∈ Bs then leadL Λ j else ∅
    have hpend : pendL Λ Bs v = mid ∪ ld := by
      ext k
      simp only [pendL, mid, ld, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hl, hb⟩
        rcases Nat.lt_or_eq_of_le hl.2 with h | h
        · exact Or.inl ⟨hl, h, hb⟩
        · right
          have hc : Λ.W.cons k = j := Fin.ext h.symm
          rw [hc] at hb
          simp [hb, leadL, hc]
      · rintro (⟨hl, -, hb⟩ | h)
        · exact ⟨hl, hb⟩
        · split_ifs at h with hj
          · have hc : Λ.W.cons k = j := (Finset.mem_filter.1 h).2
            exact ⟨Λ.live_of_cons_eq hc, hc ▸ hj⟩
          · simp at h
    have hpend' : pendL Λ Bs (v + 1) = mid ∪ badOutL Λ Bs j := by
      ext k
      simp only [pendL, mid, badOutL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      simp only [Layout.Live]
      constructor
      · rintro ⟨⟨h1, h2⟩, hb⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h | h
        · exact Or.inl ⟨⟨h, by omega⟩, by omega, hb⟩
        · exact Or.inr ⟨Fin.ext h, hb⟩
      · rintro (⟨⟨h1, -⟩, h2, hb⟩ | ⟨hp, hb⟩)
        · exact ⟨⟨by omega, h2⟩, hb⟩
        · have := Λ.prod_lt_cons k
          rw [hp] at this
          exact ⟨⟨by rw [hp]; exact Nat.lt_succ_self v, this⟩, hb⟩
    have hout : outL Λ j = trailL Λ Bs j ∪ badOutL Λ Bs j := by
      ext k
      simp only [outL, trailL, badOutL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    -- liveness, hence commutation
    have hmidL : ∀ k ∈ mid, Λ.Live v k := fun k hk => (Finset.mem_filter.1 hk).2.1
    have hmid_blk : ∀ k ∈ mid, Λ.lblk k ∉ Λ.blk j := fun k hk => by
      obtain ⟨⟨h1, -⟩, h2, -⟩ := (Finset.mem_filter.1 hk).2
      exact Λ.lblk_between k j h1 h2
    have hout_blk : ∀ k ∈ outL Λ j, Λ.lblk k ∈ Λ.blk j := fun k hk => by
      have := (Finset.mem_filter.1 hk).2
      rw [← this]
      exact Λ.lblk_prod k
    have houtL : ∀ k ∈ outL Λ j, Λ.Live (v + 1) k := fun k hk =>
      Λ.live_of_prod_eq (Finset.mem_filter.1 hk).2
    have htrail_sub : trailL Λ Bs j ⊆ outL Λ j := by
      intro k hk
      simp only [trailL, outL, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    have hbad_sub : badOutL Λ Bs j ⊆ outL Λ j := by
      intro k hk
      simp only [badOutL, outL, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    have hdisj_out : Disjoint (trailL Λ Bs j) (badOutL Λ Bs j) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      exact (Finset.mem_filter.1 hk).2.2 (Finset.mem_filter.1 hk').2.2
    have hdisj_pend : Disjoint mid ld := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      have h2 := (Finset.mem_filter.1 hk).2.2.1
      simp only [ld] at hk'
      split_ifs at hk'
      · have : Λ.W.cons k = j := (Finset.mem_filter.1 hk').2
        rw [this] at h2
        exact lt_irrefl _ h2
      · simp at hk'
    have hdisj_pend' : Disjoint mid (badOutL Λ Bs j) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      have h1 := (Finset.mem_filter.1 hk).2.1.1
      have := (Finset.mem_filter.1 hk').2.1
      rw [this] at h1
      exact lt_irrefl _ h1
    have hcomm_pend : r.Comm (mid ∪ ld) := r.comm_of_live fun k hk => by
      rw [← hpend] at hk
      exact (Finset.mem_filter.1 hk).2.1
    have hcomm_pend' : r.Comm (mid ∪ badOutL Λ Bs j) := r.comm_of_live fun k hk => by
      rw [← hpend'] at hk
      exact (Finset.mem_filter.1 hk).2.1
    have hcomm_out : r.Comm (trailL Λ Bs j ∪ badOutL Λ Bs j) := r.comm_of_live fun k hk => by
      rw [← hout] at hk
      exact houtL k hk
    -- the pieces as products of channels
    have hld : r.ecP ld = if j ∈ Bs then (r.listK (leadL Λ j)).chan else 1 := by
      simp only [ld]
      split_ifs
      · exact (r.chan_listK (r.comm_of_live fun k hk =>
          Λ.live_of_cons_eq (Finset.mem_filter.1 hk).2)).symm
      · exact r.ecP_empty
    have hpiece : (r.pieceK Bs j).chan = r.ecP (trailL Λ Bs j) * (r.gad j).chan * r.ecP ld := by
      rw [hld]
      unfold pieceK
      split_ifs
      · rw [KFam.chan_comp, KFam.chan_comp, r.chan_listK (hcomm_out.mono (by simp)),
          mul_assoc]
      · rw [KFam.chan_comp, r.chan_listK (hcomm_out.mono (by simp)), mul_one]
    -- commutations
    have hc1 : Commute (r.ecP mid) (r.gad j).chan :=
      (r.commute_ecP fun k hk => (r.commute_ecc_gad (hmid_blk k hk)).symm).symm
    have hc2 : Commute (r.ecP mid) (r.ecP (outL Λ j)) :=
      r.commute_ecP_ecP fun k hk k' hk' h => hmid_blk k hk (h ▸ hout_blk k' hk')
    have hc3 : Commute (r.ecP (trailL Λ Bs j)) (r.ecP (badOutL Λ Bs j)) :=
      r.commute_ecP_ecP fun k hk k' hk' => Λ.lblk_ne_of_live
        (houtL k (htrail_sub hk)) (houtL k' (hbad_sub hk')) fun h => by
          subst h
          exact Finset.disjoint_left.1 hdisj_out hk hk'
    -- the step
    have key : r.ecP (outL Λ j) * (r.gad j).chan * r.ecP (pendL Λ Bs v) =
        r.ecP (pendL Λ Bs (v + 1)) * (r.pieceK Bs j).chan := by
      rw [hpend, hpend', r.ecP_union hdisj_pend hcomm_pend, r.ecP_union hdisj_pend' hcomm_pend',
        hpiece]
      calc r.ecP (outL Λ j) * (r.gad j).chan * (r.ecP mid * r.ecP ld)
          = r.ecP (outL Λ j) * (r.ecP mid * (r.gad j).chan) * r.ecP ld := by
            rw [hc1.eq]; simp only [mul_assoc]
        _ = r.ecP mid * r.ecP (outL Λ j) * (r.gad j).chan * r.ecP ld := by
            rw [← mul_assoc, hc2.eq]
        _ = r.ecP mid * (r.ecP (badOutL Λ Bs j) * r.ecP (trailL Λ Bs j)) * (r.gad j).chan *
              r.ecP ld := by
            rw [hout, r.ecP_union hdisj_out hcomm_out, hc3.eq]
        _ = r.ecP mid * r.ecP (badOutL Λ Bs j) *
              (r.ecP (trailL Λ Bs j) * (r.gad j).chan * r.ecP ld) := by
            simp only [mul_assoc]
    have hft : r.ftState (v + 1) = r.ecP (outL Λ j) ((r.gad j).chan (r.ftState v)) := by
      simp only [ftState, hlt, dite_true]
      rfl
    have hsim : r.simState Bs (v + 1) = (r.pieceK Bs j).chan (r.simState Bs v) := by
      simp only [simState, hlt, dite_true]
      rfl
    rw [hft, hsim, ih]
    exact congrArg (fun f : Module.End ℂ _ => f (r.simState Bs v)) key

end Realization

end MBSim

/-! ### Filters -/

section Filter

variable {X : Type} [Fintype X]

/-- A map whose Kraus operators all land in the range of the Hermitian `Q` produces states
filtered by `Q` on both sides. -/
theorem filter_app {Q : Matrix X X ℂ} (hQ : Q.IsHermitian) {K : KFam X}
    (hK : ∀ a, Q * K.op a = K.op a) (σ : Matrix X X ℂ) :
    Q * K.app σ = K.app σ ∧ K.app σ * Q = K.app σ := by
  constructor
  · simp only [KFam.app, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hK a]
  · simp only [KFam.app, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := congrArg conjTranspose (hK a)
    rw [conjTranspose_mul, hQ.eq] at h
    rw [Matrix.mul_assoc, h]

/-- A map whose Kraus operators commute with the Hermitian `Q` keeps states filtered by `Q`. -/
theorem filter_app_of_commute {Q : Matrix X X ℂ} (hQ : Q.IsHermitian) {K : KFam X}
    (hK : ∀ a, Q * K.op a = K.op a * Q) {σ : Matrix X X ℂ} (h1 : Q * σ = σ) (h2 : σ * Q = σ) :
    Q * K.app σ = K.app σ ∧ K.app σ * Q = K.app σ := by
  constructor
  · simp only [KFam.app, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hK a, Matrix.mul_assoc (K.op a) Q σ, h1]
  · simp only [KFam.app, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := congrArg conjTranspose (hK a)
    rw [conjTranspose_mul, conjTranspose_mul, hQ.eq] at h
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.mul_assoc (K.op a) σ Q, h2]

end Filter

namespace MBSim

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {P : MBSim C Λ Xb R Le Lg}

omit [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] in
theorem posSemidef_initState (P : MBSim C Λ Xb R Le Lg) : P.initState.PosSemidef := by
  have h : P.initState = P.decᴴ * (P.dec * P.initState * P.decᴴ) * P.dec := by
    simp only [← Matrix.mul_assoc, P.dec_isometry, Matrix.one_mul]
    rw [Matrix.mul_assoc, P.dec_isometry, Matrix.mul_one]
  rw [h, P.dec_initState]
  simpa using ((posSemidef_vecMulVec_self_star C.input).kronecker P.initEnv_psd)
    |>.conjTranspose_mul_mul_same P.dec

namespace Realization

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (Bs : Finset (Fin (n + 2)))

theorem simState_succ (v : ℕ) (hv : v < n + 2) :
    r.simState Bs (v + 1) = (r.pieceK Bs ⟨v, hv⟩).app (r.simState Bs v) := by
  simp only [simState, hv, dite_true]

theorem posSemidef_simState : ∀ v, (r.simState Bs v).PosSemidef
  | 0 => P.posSemidef_initState
  | v + 1 => by
    by_cases hv : v < n + 2
    · rw [r.simState_succ Bs v hv]
      exact KFam.posSemidef_app _ (posSemidef_simState v)
    · simp only [simState, hv, dite_false]
      exact posSemidef_simState v

/-- The piece of the producer of a link whose consumer is good absorbs a filter absorbed by the EC
gadget of the link and acting on its block. -/
theorem pieceK_absorb {w : Fin (n + 2)} {k : Lk} (hk : k ∈ trailL Λ Bs w)
    {Q : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ} (hQs : ManyBody.IsSupportedOn Q {Λ.lblk k})
    (hQ : ∀ a, Q * (r.ec k).op a = (r.ec k).op a) :
    ∀ a, Q * (r.pieceK Bs w).op a = (r.pieceK Bs w).op a := by
  have hT : ∀ b, Q * (r.listK (trailL Λ Bs w)).op b = (r.listK (trailL Λ Bs w)).op b := by
    refine r.absorb_listComp Q k hQ _ (Finset.mem_toList.2 hk) fun k' hk' hne b => ?_
    have hk'' := Finset.mem_toList.1 hk'
    have hprod : Λ.W.prod k' = Λ.W.prod k :=
      (Finset.mem_filter.1 hk'').2.1.trans (Finset.mem_filter.1 hk).2.1.symm
    have hblk : Λ.lblk k ≠ Λ.lblk k' := fun h => hne (Λ.lblk_inj k' k hprod h.symm)
    exact hQs.commute_of_disjoint (r.ec_supp k' b) (Finset.disjoint_singleton.2 hblk)
  have hcomp : ∀ G : KFam (∀ b, Xb b), ∀ a,
      Q * ((r.listK (trailL Λ Bs w)).comp G).op a = ((r.listK (trailL Λ Bs w)).comp G).op a := by
    intro G a
    change Q * ((r.listK (trailL Λ Bs w)).op a.2 * G.op a.1) =
      (r.listK (trailL Λ Bs w)).op a.2 * G.op a.1
    rw [← Matrix.mul_assoc, hT]
  by_cases hw : w ∈ Bs
  · rw [pieceK, ite_eq_left hw]
    exact hcomp _
  · rw [pieceK, ite_eq_right hw]
    exact hcomp _

/-- **The state before a good location is filtered by the leading EC gadgets.** Let `k` be an
input link of a location `j ∉ Bs`, and `Q` a Hermitian filter on the block of `k` absorbed by the
EC gadget of `k`. In the simulation that EC gadget ends the piece of the producer of `k`, and the
pieces between act on other blocks, so the state before the piece of `j` is filtered by `Q`. -/
theorem simState_filter {j : Fin (n + 2)} (hj : j ∉ Bs) {k : Lk} (hkj : Λ.W.cons k = j)
    {Q : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ} (hQh : Q.IsHermitian)
    (hQs : ManyBody.IsSupportedOn Q {Λ.lblk k}) (hQ : ∀ a, Q * (r.ec k).op a = (r.ec k).op a) :
    Q * r.simState Bs j.val = r.simState Bs j.val ∧
      r.simState Bs j.val * Q = r.simState Bs j.val := by
  set w : Fin (n + 2) := Λ.W.prod k
  have hwj : w.val < j.val := hkj ▸ Λ.prod_lt_cons k
  have key : ∀ m, w.val + 1 + m ≤ j.val →
      Q * r.simState Bs (w.val + 1 + m) = r.simState Bs (w.val + 1 + m) ∧
        r.simState Bs (w.val + 1 + m) * Q = r.simState Bs (w.val + 1 + m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [add_zero, r.simState_succ Bs w.val w.isLt]
      have hk : k ∈ trailL Λ Bs ⟨w.val, w.isLt⟩ := by
        simp only [trailL, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨rfl, hkj ▸ hj⟩
      exact filter_app hQh (r.pieceK_absorb Bs hk hQs hQ) _
    | succ m ih =>
      intro hm
      have hv : w.val + 1 + m < n + 2 := by omega
      rw [← add_assoc, r.simState_succ Bs _ hv]
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine filter_app_of_commute hQh (fun a => ?_) h1 h2
      have hnot : Λ.lblk k ∉ Λ.blk ⟨w.val + 1 + m, hv⟩ :=
        Λ.lblk_between k _ (by simp only [w]; omega) (by rw [hkj]; simp only; omega)
      exact hQs.commute_of_disjoint (r.suppOn_pieceK Bs _ a)
        (Finset.disjoint_singleton_left.2 hnot)
  have := key (j.val - w.val - 1) (by omega)
  rwa [show w.val + 1 + (j.val - w.val - 1) = j.val by omega] at this

/-- The rectangle of the location `j`, truncated by `cut`: its gadget followed by the EC gadgets of
its output links that are not cut (Definitions 14.2, 14.3). -/
noncomputable def rectK (j : Fin (n + 2)) (cut : Lk → Bool) : KFam (∀ b, Xb b) :=
  (r.listK (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false)).comp (r.gad j)

/-- After all the time steps the simulation has the final state of `FT(C)`. -/
theorem simState_last : r.simState Bs (n + 2) = r.ftState (n + 2) := by
  rw [r.ftState_eq Bs (n + 2) le_rfl, pendL_last Λ Bs, r.ecP_empty]
  rfl

end Realization

variable (P) in
/-- **Correctness of good exRecs for several blocks** (Gottesman, Definitions 14.5, 14.6 and 14.8
in Hilbert space, the conclusion of Theorem 14.1), for the badness criterion `Bad`: for every
realization and every location `j` whose exRec, truncated by `cut`, does not satisfy the
criterion, there are a filter `Pf` on the syndrome register and, for every input link `k` of `j`, a
Hermitian filter `Q k` on the block of `k` such that

* the leading EC gadget of `k` produces outputs in the range of `Q k`;
* states in the range of all the `Q k` decode into the range of `1 ⊗ Pf` (for the preparation:
  the decoded initial syndrome is in the range of `Pf`);
* the rectangle (the gadget of `j` and the EC gadgets of its output links not cut), in decoded
  coordinates, acts on the inputs filtered by `inProj j ⊗ Pf` as `C.gate j` times an operator on
  the syndrome register and the environments. -/
def Correct (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop) : Prop :=
  ∀ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ) (j : Fin (n + 2)) (cut : Lk → Bool),
    ¬ Bad j cut (Λ.W.faultsIn Φ j cut) →
    ∃ (Pf : Matrix R R ℂ) (Q : Lk → Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ),
      Pf.IsHermitian ∧ Pf * Pf = Pf ∧ (j.val = 0 → Pf * P.initEnv = P.initEnv) ∧
      (∀ k, Λ.W.cons k = j → (Q k).IsHermitian ∧ ManyBody.IsSupportedOn (Q k) {Λ.lblk k} ∧
        ∀ a, Q k * (r.ec k).op a = (r.ec k).op a) ∧
      (j.val ≠ 0 → ∀ σ : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ,
        (∀ k, Λ.W.cons k = j → Q k * σ = σ) →
        (StripSim.inProj C j ⊗ₖ Pf) * (P.dec * σ * P.decᴴ) = P.dec * σ * P.decᴴ) ∧
      CorrectOn P.dec (StripSim.inProj C j) Pf (C.gate j) (r.rectK j cut)

/-! ### Lemma 14.5 for several blocks -/

section Simulation

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ)
  {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

omit [Fintype B] [DecidableEq B] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] in
theorem trailL_badBy (j : Fin (n + 2)) :
    trailL Λ (Λ.W.badBy Bad Φ) j =
      univ.filter fun k => Λ.W.prod k = j ∧ Λ.W.cutBy Bad Φ j k = false := by
  ext k
  simp only [trailL, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp, hb⟩
    refine ⟨hp, ?_⟩
    rw [Λ.W.cutBy_of_prod_eq hp]
    rw [DagExRec.Wiring.mem_badBy_iff_flagBy] at hb
    simpa using hb
  · rintro ⟨hp, hc⟩
    refine ⟨hp, ?_⟩
    rw [Λ.W.cutBy_of_prod_eq hp] at hc
    rw [DagExRec.Wiring.mem_badBy_iff_flagBy, hc]
    simp

/-- At a good location the piece is the rectangle truncated as Procedure 14.1 decides. -/
theorem Realization.pieceK_of_not_bad {j : Fin (n + 2)} (hj : j ∉ Λ.W.badBy Bad Φ) :
    r.pieceK (Λ.W.badBy Bad Φ) j = r.rectK j (Λ.W.cutBy Bad Φ j) := by
  rw [Realization.pieceK, ite_eq_right hj, Realization.rectK, trailL_badBy]

variable (Bad) in
/-- **The map of the location `j` of `C` in the simulation** (Lemma 14.5): at a bad location, the
piece of `FT(C)` assigned to it, in decoded coordinates; at a good location, the ideal gate times
the syndrome operators given by the correctness of its exRec. -/
noncomputable def Realization.simLoc (hP : P.Correct Bad) (j : Fin (n + 2)) : KFam (L × R) :=
  if hj : j ∈ Λ.W.badBy Bad Φ then
    (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec
  else
    let h := hP Φ r j (Λ.W.cutBy Bad Φ j) fun hb => hj (Λ.W.mem_badBy_iff.mpr hb)
    goodFam (C.gate j) h.choose fun k => (h.choose_spec.choose_spec.2.2.2.2.2 k).choose

theorem Realization.simLoc_of_bad (hP : P.Correct Bad) {j : Fin (n + 2)}
    (hj : j ∈ Λ.W.badBy Bad Φ) :
    r.simLoc Bad hP j = (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec := by
  rw [Realization.simLoc, dite_eq_left hj]

theorem Realization.simLoc_of_not_bad (hP : P.Correct Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) :
    ∃ (Pf : Matrix R R ℂ) (Q : Lk → Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ)
      (A : (r.rectK j (Λ.W.cutBy Bad Φ j)).idx → Matrix R R ℂ),
      Pf.IsHermitian ∧ Pf * Pf = Pf ∧ (j.val = 0 → Pf * P.initEnv = P.initEnv) ∧
      (∀ k, Λ.W.cons k = j → (Q k).IsHermitian ∧ ManyBody.IsSupportedOn (Q k) {Λ.lblk k} ∧
        ∀ a, Q k * (r.ec k).op a = (r.ec k).op a) ∧
      (j.val ≠ 0 → ∀ σ : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ,
        (∀ k, Λ.W.cons k = j → Q k * σ = σ) →
        (StripSim.inProj C j ⊗ₖ Pf) * (P.dec * σ * P.decᴴ) = P.dec * σ * P.decᴴ) ∧
      (∀ a, P.dec * (r.rectK j (Λ.W.cutBy Bad Φ j)).op a * P.decᴴ *
          (StripSim.inProj C j ⊗ₖ Pf) = (C.gate j * StripSim.inProj C j) ⊗ₖ A a) ∧
      r.simLoc Bad hP j = goodFam (C.gate j) Pf A := by
  set h := hP Φ r j (Λ.W.cutBy Bad Φ j) fun hb => hj (Λ.W.mem_badBy_iff.mpr hb)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.choose_spec.choose_spec
  refine ⟨h.choose, h.choose_spec.choose, fun a => (h6 a).choose, h1, h2, h3, h4, h5,
    fun a => (h6 a).choose_spec, ?_⟩
  rw [Realization.simLoc, dite_eq_right hj]

/-- The decoded state of the simulation before the piece of the location `v`. -/
noncomputable def Realization.dstate (v : ℕ) : Matrix (L × R) (L × R) ℂ :=
  P.dec * r.simState (Λ.W.badBy Bad Φ) v * P.decᴴ

/-- **The decoded state before a good location is filtered.** -/
theorem Realization.dstate_filter {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) {Pf : Matrix R R ℂ} (hPf : Pf.IsHermitian)
    {Q : Lk → Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ}
    (h0 : j.val = 0 → Pf * P.initEnv = P.initEnv)
    (hlead : ∀ k, Λ.W.cons k = j → (Q k).IsHermitian ∧ ManyBody.IsSupportedOn (Q k) {Λ.lblk k} ∧
      ∀ a, Q k * (r.ec k).op a = (r.ec k).op a)
    (hfilt : j.val ≠ 0 → ∀ σ : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ,
      (∀ k, Λ.W.cons k = j → Q k * σ = σ) →
      (StripSim.inProj C j ⊗ₖ Pf) * (P.dec * σ * P.decᴴ) = P.dec * σ * P.decᴴ) :
    (StripSim.inProj C j ⊗ₖ Pf) * r.dstate (Bad := Bad) j.val = r.dstate (Bad := Bad) j.val ∧
      r.dstate (Bad := Bad) j.val * (StripSim.inProj C j ⊗ₖ Pf) =
        r.dstate (Bad := Bad) j.val := by
  have hQP : (StripSim.inProj C j ⊗ₖ Pf).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, (StripSim.inProj_isHermitian j).eq, hPf.eq]
  have hherm : (r.dstate (Bad := Bad) j.val).IsHermitian := by
    have hpsd := (r.posSemidef_simState (Λ.W.badBy Bad Φ) j.val).conjTranspose_mul_mul_same
      P.decᴴ
    rw [conjTranspose_conjTranspose] at hpsd
    exact hpsd.isHermitian
  have hleft : (StripSim.inProj C j ⊗ₖ Pf) * r.dstate (Bad := Bad) j.val =
      r.dstate (Bad := Bad) j.val := by
    by_cases hj0 : j.val = 0
    · have hσ : P.initEnv * Pf = P.initEnv := by
        have := congrArg conjTranspose (h0 hj0)
        rwa [conjTranspose_mul, hPf.eq, P.initEnv_psd.isHermitian.eq] at this
      have hQ : StripSim.inProj C j = vecMulVec C.input (star C.input) := by
        simp [StripSim.inProj, hj0]
      have hPi := StripSim.inProj_mul_self (C := C) j
      rw [hQ] at hPi
      rw [Realization.dstate, hj0]
      change (StripSim.inProj C j ⊗ₖ Pf) * (P.dec * P.initState * P.decᴴ) =
        P.dec * P.initState * P.decᴴ
      rw [P.dec_initState, hQ, ← mul_kronecker_mul, hPi, h0 hj0]
    · exact hfilt hj0 _ fun k hk => (r.simState_filter _ hj hk (hlead k hk).1 (hlead k hk).2.1
        (hlead k hk).2.2).1
  refine ⟨hleft, ?_⟩
  have := congrArg conjTranspose hleft
  rwa [conjTranspose_mul, hQP.eq, hherm.eq] at this

theorem Realization.dstate_succ (v : ℕ) (hv : v < n + 2) :
    r.dstate (Bad := Bad) (v + 1) =
      ((r.pieceK (Λ.W.badBy Bad Φ) ⟨v, hv⟩).conj P.dec).app (r.dstate (Bad := Bad) v) := by
  rw [Realization.dstate, Realization.dstate, r.simState_succ _ v hv,
    KFam.app_conj P.dec_isometry]

/-- The simulated location is trace preserving and acts on the decoded state of the simulation as
the piece of `FT(C)` assigned to it. -/
theorem Realization.simLoc_spec (hP : P.Correct Bad) (j : Fin (n + 2)) :
    (r.simLoc Bad hP j).IsTP ∧
      (r.simLoc Bad hP j).app (r.dstate (Bad := Bad) j.val) =
        r.dstate (Bad := Bad) (j.val + 1) := by
  rw [r.dstate_succ j.val j.isLt]
  by_cases hj : j ∈ Λ.W.badBy Bad Φ
  · rw [r.simLoc_of_bad hP hj]
    exact ⟨KFam.IsTP.conj P.dec_isometry P.dec_unitary (r.isTP_pieceK _ j), rfl⟩
  · obtain ⟨Pf, Q, A, hPf, hPP, h0, hlead, hfilt, hA, heq⟩ := r.simLoc_of_not_bad hP hj
    have hspec := goodFam_spec P.dec_isometry P.dec_unitary (C.gate_isometry j)
      (StripSim.inProj_isHermitian j) (StripSim.inProj_mul_self j) (StripSim.inProj_ne_zero j)
      hPf hPP ((r.isTP_listK _).comp (r.gad_tp j)) hA
    obtain ⟨hf1, hf2⟩ := r.dstate_filter hj hPf h0 hlead hfilt
    rw [heq, r.pieceK_of_not_bad hj]
    exact ⟨hspec.1, hspec.2 _ hf1 hf2⟩

theorem Realization.simLoc_ideal (hP : P.Correct Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) (k : (r.simLoc Bad hP j).idx) :
    ∃ A : Matrix R R ℂ, (r.simLoc Bad hP j).op k = C.gate j ⊗ₖ A := by
  obtain ⟨Pf, Q, A, -, -, -, -, -, -, heq⟩ := r.simLoc_of_not_bad hP hj
  revert k
  rw [heq]
  exact goodFam_op_ideal _ _ _

variable (Bad) in
/-- **The realization of the noisy `C` that simulates `r`** (Lemma 14.5 for several blocks). -/
noncomputable def Realization.simReal (hP : P.Correct Bad) :
    C.Realization R (Λ.W.badBy Bad Φ) where
  env := P.initEnv
  env_psd := P.initEnv_psd
  env_trace := P.initEnv_trace
  loc := r.simLoc Bad hP
  loc_tp j := (r.simLoc_spec hP j).1
  loc_ideal _ hj k := r.simLoc_ideal hP hj k

theorem Realization.simReal_state (hP : P.Correct Bad) :
    ∀ m, m ≤ n + 2 → (r.simReal Bad hP).state m = r.dstate (Bad := Bad) m
  | 0, _ => by
    rw [StripCircuit.Realization.state, HilbertStrip.KFam.chain, KFam.app_one,
      Realization.dstate]
    change _ = P.dec * P.initState * P.decᴴ
    rw [P.dec_initState]
    rfl
  | m + 1, hm => by
    rw [StripCircuit.Realization.state_succ, Realization.simReal_state hP m (by omega)]
    have hloc : (r.simReal Bad hP).locN m = r.simLoc Bad hP ⟨m, by omega⟩ := by
      simp only [StripCircuit.Realization.locN, show m < n + 2 by omega, dite_true]
      rfl
    rw [hloc]
    exact (r.simLoc_spec hP ⟨m, by omega⟩).2

/-- **Lemma 14.5 in Hilbert space for multi-block circuits with arbitrary gates** (Gottesman,
p. 266, with Section 14.4.3 and Procedure 14.1). Let every good exRec of the multi-block `FT(C)`
be correct (`MBSim.Correct`), every block carrying its own persistent environment. For every fault
path `Φ` and every realization of the noisy `FT(C)` confined to it, the output of `FT(C)` has the
distribution of the output of `C` in which the bad locations of `Φ` (Procedure 14.1) are noisy
locations (the pieces of `FT(C)` assigned to them, in decoded coordinates) and every other
location is ideal. -/
theorem Realization.simReal_out (hP : P.Correct Bad) [DecidableEq Out] :
    (r.simReal Bad hP).out = r.out := by
  funext o
  rw [StripCircuit.Realization.out, r.simReal_state hP (n + 2) le_rfl, Realization.dstate,
    r.simState_last]
  rfl

end Simulation

/-! ### Theorem 14.2, the noisy `FT(C)`, and level reduction (Theorem 14.6) -/

section LevelReduction

variable {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

omit [Fintype B] [DecidableEq B] [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] in
/-- Without faults no location is bad, when the empty set of faults is not bad. -/
theorem badBy_empty (hBad : ∀ j cut, ¬ Bad j cut ∅) :
    Λ.W.badBy Bad (∅ : Finset (Site n Lk Le Lg)) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  rw [DagExRec.Wiring.mem_badBy_iff] at hj
  have h : Λ.W.faultsIn (∅ : Finset (Site n Lk Le Lg)) j (Λ.W.cutBy Bad ∅ j) = ∅ :=
    Finset.filter_empty _
  rw [h] at hj
  exact hBad _ _ hj

/-- **Theorem 14.2 in Hilbert space for multi-block circuits with arbitrary gates** (Gottesman,
p. 253): if no exRec is bad for the fault path `Φ`, the output of `FT(C)` has the ideal outcome
distribution of `C`, for every realization of the faults of `Φ`. -/
theorem Realization.out_eq_ideal (hP : P.Correct Bad) [DecidableEq Out]
    {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (h : Λ.W.badBy Bad Φ = ∅) :
    r.out = C.ideal := by
  rw [← r.simReal_out hP]
  exact (r.simReal Bad hP).out_eq_ideal_of_eq_empty h

variable (P Bad)

/-- **The noisy multi-block `FT(C)`** as a `NoisyCircuit` on the locations of `FT(C)`. Its ideal
distribution is that of `C`; that a fault-free realization has it is Theorem 14.2, and that every
outcome distribution is a probability distribution follows from Lemma 14.5. -/
noncomputable def ftNoisy [Fintype Out] [DecidableEq Out] (hP : P.Correct Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) : NoisyCircuit (Site n Lk Le Lg) Out where
  Real Φ := P.Realization Φ
  out r := r.out
  ideal := C.ideal
  isProbDist_out r := by
    rw [← r.simReal_out hP]
    exact StripCircuit.Realization.isProbDist_out _
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.out_eq_ideal hP (badBy_empty hBad)

/-- **Level reduction for multi-block circuits with arbitrary gates** (Gottesman, Lemma 14.5 and
Theorem 14.6, with Procedure 14.1): the noisy multi-block `FT(C)` and the noisy `C` form a
`LevelReduction`, with the bad locations of Procedure 14.1 and malignant families with disjoint
witnesses. -/
noncomputable def levelReduction [Fintype Out] [DecidableEq Out] (hP : P.Correct Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) (mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg)))
    (hwit : ∀ Φ : Finset (Site n Lk Le Lg), ∃ g : Fin (n + 2) → Finset (Site n Lk Le Lg),
      (∀ j ∈ Λ.W.badBy Bad Φ, g j ∈ mal j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ Λ.W.badBy Bad Φ, ∀ j' ∈ Λ.W.badBy Bad Φ, j ≠ j' → Disjoint (g j) (g j')) :
    LevelReduction (P.ftNoisy Bad hP hBad) (C.noisy R) where
  bad := Λ.W.badBy Bad
  malignant := mal
  sim r := ⟨r.simReal Bad hP, r.simReal_out hP⟩
  exists_disjoint_witness := hwit

variable {P Bad}

omit [Fintype B] [DecidableEq B] [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] in
/-- Disjoint witnesses for a criterion whose bad sets contain malignant sets (Definition 14.7),
for the truncations of Procedure 14.1 on the circuit graph (Section 14.4.1). -/
theorem exists_disjoint_witness_of_fam {mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))}
    (hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ mal j, U ⊆ S) (Φ : Finset (Site n Lk Le Lg)) :
    ∃ g : Fin (n + 2) → Finset (Site n Lk Le Lg),
      (∀ j ∈ Λ.W.badBy Bad Φ, g j ∈ mal j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ Λ.W.badBy Bad Φ, ∀ j' ∈ Λ.W.badBy Bad Φ, j ≠ j' → Disjoint (g j) (g j') := by
  obtain ⟨g, hg, hd⟩ := Λ.W.exists_disjoint_witnessBy hfam Φ
  exact ⟨g, fun j hj => ⟨(hg j hj).1, (hg j hj).2.trans (Λ.W.faultsIn_subset _ _ _)⟩, hd⟩

/-- **Theorem 14.6 for multi-block circuits with arbitrary gates** (Gottesman, p. 267,
eq. (14.42)): if the good exRecs of the multi-block `FT(C)` are correct and every bad set of faults
contains a malignant set of its location, every adversarial local stochastic noise `ν` on `FT(C)`
is simulated, with the same outcome distribution, by an adversarial local stochastic noise on `C`
whose rate at `j` is the sum over the malignant sets `S` of `j` of `∏_{l ∈ S} p_l`. -/
theorem exists_reduced_noise [Fintype Out] [DecidableEq Out] (hP : P.Correct Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) {mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))}
    (hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ mal j, U ⊆ S) {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftNoisy Bad hP hBad) I) :
    ∃ ν' : AdvNoise (C.noisy R) I, ν'.out = ν.out ∧
      ∀ j, ν'.rate j = ∑ S ∈ mal j, ∏ l ∈ S, ν.rate l :=
  ⟨(P.levelReduction Bad hP hBad mal (exists_disjoint_witness_of_fam hfam)).reduce ν,
    LevelReduction.reduce_out _ ν, fun _ => rfl⟩

end LevelReduction

/-! #### The criterion of Definition 14.4 -/

section Count

variable {t : ℕ}

omit [Fintype B] [DecidableEq B] [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] in
theorem not_countBad_empty (j : Fin (n + 2)) (cut : Lk → Bool) :
    ¬ DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t j cut ∅ := by
  simp

variable (P) [Fintype Out] [DecidableEq Out]

/-- The multi-block level reduction for the criterion of Definition 14.4 (a good exRec has at most
`t` faults), with malignant sets all sets of `t + 1` locations of an exRec. -/
noncomputable def countLevelReduction
    (hP : P.Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) :
    LevelReduction (P.ftNoisy _ hP not_countBad_empty) (C.noisy R) :=
  P.levelReduction _ hP not_countBad_empty
    (fun j => (Λ.W.exRec j fun _ => false).powersetCard (t + 1))
    fun Φ => Λ.W.exists_disjoint_witness_full Φ

variable {P}

/-- **Theorem 14.6 for multi-block circuits with arbitrary gates** (Gottesman, p. 267,
eqs. (14.42) and (14.49)): if the good exRecs of the multi-block `FT(C)` (at most `t` faults) are
correct and every exRec has at most `A` locations, adversarial local stochastic noise of rate at
most `q` on `FT(C)` is simulated, with the same outcome distribution, by adversarial local
stochastic noise of rate at most `A.choose (t + 1) * q ^ (t + 1)` on `C`. -/
theorem levelReduces_count
    (hP : P.Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (P.ftNoisy _ hP not_countBad_empty) (C.noisy R) q
      (A.choose (t + 1) * q ^ (t + 1)) :=
  (P.countLevelReduction hP).levelReduces_choose (fun j => Λ.W.exRec j fun _ => false)
    (fun _ => subset_rfl) hA hq

/-- **One level of the threshold theorem for multi-block circuits with arbitrary gates**
(Gottesman, Theorem 10.4 and eq. (14.59), one level): under the hypotheses of
`levelReduces_count`, every adversarial local stochastic noise of rate at most `q` on `FT(C)`
gives an outcome distribution within `(n + 2) * A.choose (t + 1) * q ^ (t + 1)` of the ideal
outcome distribution of `C`, in statistical distance. -/
theorem statDist_out_le
    (hP : P.Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    {I : Type*} [Fintype I] (ν : AdvNoise (P.ftNoisy _ hP not_countBad_empty) I) {q : ℝ}
    (hq : 0 ≤ q) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out C.ideal ≤ (n + 2) * (A.choose (t + 1) * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := levelReduces_count hP hA I hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  exact_mod_cast h

end Count

end MBSim

/-! ### The layout of a circuit from the blocks of its locations -/

namespace Layout

section OfBlocks

variable {n : ℕ} {B : Type} [DecidableEq B] (blk : Fin (n + 2) → Finset B)

/-- The links of a circuit whose location `j` acts on the blocks `blk j`: a location `j ≤ n` (not
the final measurement) and a block it acts on. -/
abbrev BLink : Type :=
  {p : Fin (n + 1) × B // p.2 ∈ blk p.1.castSucc}

variable (hlast : ∀ b, b ∈ blk (Fin.last (n + 1)))
include hlast

/-- The first time after `v` at which a location acts on the block `b`. -/
def nextTime (v : ℕ) (hv : v ≤ n) (b : B) : ℕ :=
  Nat.find (p := fun u => v < u ∧ ∃ h : u < n + 2, b ∈ blk ⟨u, h⟩)
    ⟨n + 1, by omega, by omega, hlast b⟩

theorem nextTime_spec (v : ℕ) (hv : v ≤ n) (b : B) :
    v < nextTime blk hlast v hv b ∧ ∃ h : nextTime blk hlast v hv b < n + 2,
      b ∈ blk ⟨nextTime blk hlast v hv b, h⟩ :=
  Nat.find_spec (p := fun u => v < u ∧ ∃ h : u < n + 2, b ∈ blk ⟨u, h⟩) _

theorem nextTime_le (v : ℕ) (hv : v ≤ n) (b : B) : nextTime blk hlast v hv b ≤ n + 1 :=
  Nat.find_min' (p := fun u => v < u ∧ ∃ h : u < n + 2, b ∈ blk ⟨u, h⟩) _
    ⟨by omega, by omega, hlast b⟩

theorem notMem_of_lt_nextTime (v : ℕ) (hv : v ≤ n) (b : B) {u : ℕ} (hvu : v < u)
    (hu : u < nextTime blk hlast v hv b) (hu2 : u < n + 2) : b ∉ blk ⟨u, hu2⟩ :=
  fun hb => Nat.find_min (p := fun u => v < u ∧ ∃ h : u < n + 2, b ∈ blk ⟨u, h⟩) _ hu
    ⟨hvu, hu2, hb⟩

/-- **The layout of a circuit from the blocks of its locations**: the link of a location `j ≤ n`
and a block `b ∈ blk j` enters the next location acting on `b` (every block is measured at the
end, `hlast`). -/
def ofBlocks : Layout n B (BLink blk) where
  W :=
    { prod := fun p => p.val.1.castSucc
      cons := fun p => ⟨nextTime blk hlast p.val.1.val (Nat.lt_succ_iff.1 p.val.1.isLt) p.val.2,
        by
          have := nextTime_le blk hlast p.val.1.val (Nat.lt_succ_iff.1 p.val.1.isLt) p.val.2
          omega⟩
      rk := fun j => j.val
      rk_lt := fun p =>
        (nextTime_spec blk hlast p.val.1.val (Nat.lt_succ_iff.1 p.val.1.isLt) p.val.2).1
      depth := n + 2
      rk_lt_depth := fun j => j.isLt }
  rk_eq _ := rfl
  blk := blk
  lblk p := p.val.2
  lblk_prod p := p.property
  lblk_cons p := by
    obtain ⟨_, h, hb⟩ :=
      nextTime_spec blk hlast p.val.1.val (Nat.lt_succ_iff.1 p.val.1.isLt) p.val.2
    exact hb
  lblk_between p j h1 h2 :=
    notMem_of_lt_nextTime blk hlast p.val.1.val (Nat.lt_succ_iff.1 p.val.1.isLt) p.val.2 h1 h2
      j.isLt
  lblk_inj p p' h1 h2 := by
    have : p.val.1 = p'.val.1 := Fin.castSucc_injective _ h1
    exact Subtype.ext (Prod.ext this h2)

end OfBlocks

end Layout

/-! ### A simulation meeting the hypotheses: the bare simulation of a block-local circuit -/

namespace BareMB

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B] {Lb : B → Type} [∀ b, Fintype (Lb b)]
  [∀ b, DecidableEq (Lb b)] {Out : Type} (C : StripCircuit n (∀ b, Lb b) Out) {Lk : Type}
  (Λ : Layout n B Lk)

/-- The decoder of the bare simulation: the identity, with a trivial syndrome register. -/
def bareDec : Matrix ((∀ b, Lb b) × Unit) (∀ b, Lb b) ℂ :=
  Matrix.of fun p y => if p.1 = y then 1 else 0

theorem bareDec_conj (M : Matrix (∀ b, Lb b) (∀ b, Lb b) ℂ) :
    bareDec * M * bareDecᴴ = M ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  ext ⟨x, u⟩ ⟨y, w⟩
  simp [bareDec, Matrix.mul_apply, conjTranspose_apply]

theorem bareDec_isometry : (bareDec (Lb := Lb))ᴴ * bareDec (Lb := Lb) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [bareDec, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  · simp [bareDec, Matrix.mul_apply, conjTranspose_apply, h, Ne.symm h, Fintype.sum_prod_type]

theorem bareDec_unitary : bareDec (Lb := Lb) * (bareDec (Lb := Lb))ᴴ = 1 := by
  have h := bareDec_conj (Lb := Lb) 1
  rw [Matrix.mul_one, one_kronecker_one] at h
  exact h

/-- **The bare multi-block simulation** of a circuit `C` whose gates act on the blocks of their
locations (`t = 0`): `FT(C)` is `C` itself, with no environment, a gadget of one location per
location of `C` and a wait location per link; a fault-free gadget applies its gate (up to a
scalar) and a fault-free wait the identity. -/
def bareSim (Le Lg : Type) : MBSim C Λ Lb Unit Le Lg where
  dec := bareDec
  dec_isometry := bareDec_isometry
  dec_unitary := bareDec_unitary
  initState := vecMulVec C.input (star C.input)
  initEnv := 1
  initEnv_psd := Matrix.PosSemidef.one
  initEnv_trace := by simp
  dec_initState := bareDec_conj _
  admEC k F K := K.IsTP ∧ SuppOn K {Λ.lblk k} ∧ (F = ∅ → ∀ a, ∃ c : ℂ, K.op a = c • 1)
  admGad j F K := K.IsTP ∧ SuppOn K (Λ.blk j) ∧ (F = ∅ → ∀ a, ∃ c : ℂ, K.op a = c • C.gate j)
  isTP_of_admEC _ _ _ h := h.1
  isTP_of_admGad _ _ _ h := h.1
  supp_of_admEC _ _ _ h := h.2.1
  supp_of_admGad _ _ _ h := h.2.1

variable {Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- **The bare multi-block simulation satisfies the hypothesis of Lemma 14.5** for the criterion
of Definition 14.4 with `t = 0`. -/
theorem bareSim_correct :
    (bareSim C Λ Le Lg).Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) 0) := by
  intro Φ r j cut hgood
  have hF : Λ.W.faultsIn Φ j cut = ∅ := by
    simpa [Finset.card_pos, ← Finset.ne_empty_iff_nonempty] using hgood
  have hmem : ∀ x ∈ Φ, Λ.W.inExRec j cut x = true → False := fun x hx hin => by
    have : x ∈ Λ.W.faultsIn Φ j cut := Finset.mem_filter.mpr ⟨hx, hin⟩
    rw [hF] at this
    exact Finset.notMem_empty _ this
  -- the gadget and the trailing EC gadgets are fault-free
  have hgad : ∀ a, ∃ c : ℂ, (r.gad j).op a = c • C.gate j := by
    refine (r.gad_adm j).2.2 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    refine hmem _ (Finset.mem_filter.mp ha).2 ?_
    exact (Λ.W.inExRec_gad (Le := Le) (Lg := fun _ => Lg) j cut j a).2 rfl
  have hec : ∀ k ∈ (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false), ∀ a,
      ∃ c : ℂ, (r.ec k).op a = c • 1 := by
    intro k hk
    refine (r.ec_adm k).2.2 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    refine hmem _ (Finset.mem_filter.mp ha).2 ?_
    exact (Λ.W.inExRec_ec (Le := Le) (Lg := fun _ => Lg) j cut k a).2
      (Or.inr (Finset.mem_filter.1 hk).2)
  have hlist : ∀ a, ∃ c : ℂ, (r.listK (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false)).op a
      = c • 1 := by
    refine KFam.listComp_op_induction (fun A => ∃ c : ℂ, A = c • 1) ⟨1, (one_smul _ _).symm⟩
      (fun A B ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c * d, by rw [hc, hd, smul_mul_smul, Matrix.one_mul]⟩) ?_
    intro F hF
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hF
    exact hec k (Finset.mem_toList.1 hk)
  refine ⟨1, fun _ => 1, isHermitian_one, Matrix.one_mul 1, fun _ => Matrix.one_mul _,
    fun k _ => ⟨isHermitian_one, ManyBody.isSupportedOn_one _, fun a => Matrix.one_mul _⟩,
    fun hj0 σ _ => ?_, fun a => ?_⟩
  · have hQ : StripSim.inProj C j = 1 := by simp [StripSim.inProj, hj0]
    rw [hQ, one_kronecker_one, Matrix.one_mul]
  · obtain ⟨c, hc⟩ := hlist a.2
    obtain ⟨d, hd⟩ := hgad a.1
    refine ⟨(c * d) • 1, ?_⟩
    change bareDec * ((r.listK _).op a.2 * (r.gad j).op a.1) * bareDecᴴ *
      (StripSim.inProj C j ⊗ₖ 1) = _
    rw [hc, hd, smul_mul_smul, Matrix.one_mul, bareDec_conj, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.smul_mul, smul_kronecker, kronecker_smul]

/-- The fault-free realization of the bare simulation (it is admissible for every fault path):
the realizations of the noisy `FT(C)` exist. -/
def idealRealization (hgate : ∀ j, ManyBody.IsSupportedOn (C.gate j) (Λ.blk j))
    (Φ : Finset (Site n Lk Le Lg)) : (bareSim C Λ Le Lg).Realization Φ where
  ec _ := ⟨Unit, fun _ => 1⟩
  gad j := ⟨Unit, fun _ => C.gate j⟩
  ec_adm k := ⟨by
      change ∑ _a : Unit, (1 : Matrix (∀ b, Lb b) (∀ b, Lb b) ℂ)ᴴ * 1 = 1
      simp,
    fun _ => ManyBody.isSupportedOn_one _, fun _ _ => ⟨1, (one_smul _ _).symm⟩⟩
  gad_adm j := ⟨by
      change ∑ _a : Unit, (C.gate j)ᴴ * C.gate j = 1
      rw [Fintype.sum_unique, C.gate_isometry],
    fun _ => hgate j, fun _ _ => ⟨1, (one_smul _ _).symm⟩⟩

end BareMB

/-! ### Example: a two-qubit circuit with a `T` gate and a `CNOT` -/

namespace Example

open Clifford in
/-- The two-qubit circuit `|00⟩ → T on qubit 0 → CNOT 0 → 1 → measurement`, with one code block
per qubit (the locations `0`, `1`, `2`, `3`: preparation, `T`, `CNOT`, measurement). -/
noncomputable def tCnot : StripCircuit 2 (Fin 2 → F2) (Fin 2 → F2) where
  gate j := if j.val = 1 then tGate 0 else if j.val = 2 then cnot 0 1 else 1
  gate_isometry j := by
    split_ifs
    · have h := tGate_mem_unitaryGroup (0 : Fin 2)
      rw [Matrix.mem_unitaryGroup_iff'] at h
      simpa [Matrix.star_eq_conjTranspose] using h
    · have h := cnot_mem_unitaryGroup (show (0 : Fin 2) ≠ 1 by decide)
      rw [Matrix.mem_unitaryGroup_iff'] at h
      simpa [Matrix.star_eq_conjTranspose] using h
    · rw [conjTranspose_one, Matrix.one_mul]
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read x := x

/-- The blocks of the locations of `tCnot`: the `T` gate acts on block `0` only. -/
def tCnotBlk : Fin 4 → Finset (Fin 2) :=
  fun j => if j.val = 1 then {0} else univ

/-- The layout of `tCnot`. -/
def tCnotLayout : Layout 2 (Fin 2) (Layout.BLink tCnotBlk) :=
  Layout.ofBlocks tCnotBlk fun b => by simp [tCnotBlk, Fin.last]

theorem tCnot_gate_supp (j : Fin 4) : ManyBody.IsSupportedOn (tCnot.gate j) (tCnotLayout.blk j) :=
    by
  change ManyBody.IsSupportedOn (tCnot.gate j) (tCnotBlk j)
  by_cases h1 : j.val = 1
  · have hT : tCnot.gate j = Qubit.onSite (0 : Fin 2) (Qubit.rot (Real.pi / 8)) := by
      simp [tCnot, h1, Clifford.tGate, Clifford.rot]
    rw [hT, show tCnotBlk j = {0} by simp [tCnotBlk, h1]]
    have heq : Qubit.onSite (0 : Fin 2) (Qubit.rot (Real.pi / 8)) =
        Matrix.piKronecker fun i => if i ∈ ({0} : Finset (Fin 2)) then Qubit.rot (Real.pi / 8)
          else 1 := by
      simp only [Qubit.onSite_eq_piKronecker]
      congr 1
      funext i
      by_cases hi : i = 0
      · subst hi
        simp
      · simp [hi]
    rw [heq]
    exact (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ {0} then Qubit.rot (Real.pi / 8)
        else 1) {0} from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  · rw [show tCnotBlk j = univ by simp [tCnotBlk, h1]]
    exact ManyBody.isSupportedOn_univ _

/-- **Theorem 14.6 for a multi-block circuit with `T` and `CNOT` gates** (non-vacuity of the
hypotheses): for the bare multi-block simulation of `tCnot`, adversarial local stochastic noise of
rate at most `q` on `FT(C)` is simulated by noise of rate at most `A q` on `C`, where `A` bounds the
number of locations of an exRec. -/
theorem tCnot_levelReduces (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((BareMB.bareSim tCnot tCnotLayout Unit Unit).ftNoisy _
      (BareMB.bareSim_correct tCnot tCnotLayout) MBSim.not_countBad_empty) (tCnot.noisy Unit) q
      ((Fintype.card (Site 2 (Layout.BLink tCnotBlk) Unit Unit)).choose (0 + 1) * q ^ (0 + 1)) :=
  MBSim.levelReduces_count (BareMB.bareSim_correct tCnot tCnotLayout)
    (fun _ => Finset.card_le_univ _) I hq

end Example

end HilbertMB
