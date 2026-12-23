/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PairSpace

/-!
# A leading-correction rectangle with its own target factories

One local device has a clean operation, a channel at each single faulty
source occurrence and an arbitrary multi-fault continuation. The local
contract concerns freshly prepared resources only. It mentions no
encoded input, logical action, subsequent extraction or output.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr

open RecoveryFaultSets PreparedFactory

noncomputable section

/-- Operations at the source boundary. The last field allows an
adversarial complete resource if two operations of this source fail. -/
structure SourceTable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
    (C : LinearCode (ZMod p) I) (G : Type) where
  clean : Source I p
  single : G → Source I p
  multiple : Finset G → Source I p
  ideal : ∀ a, ∃ c : ℂ, clean.ket a = c • syndromeTarget C.toAddSubgroup
  support : ∀ i a, SelectedSupport p (syndromeTarget C.toAddSubgroup) ((single i).ket a)

namespace SourceTable

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {G : Type}
  {C : LinearCode (ZMod p) I} (d : SourceTable C G)

def select (S : Finset G) : Source I p :=
  if h : S.Nonempty then
    if S.card = 1 then d.single h.choose else d.multiple S
  else d.clean

theorem select_clean {S : Finset G} (h : ¬ 0 < S.card) :
    d.select S = d.clean := by simp [select, ← card_pos, h]

theorem select_support {S : Finset G} (h : 0 < S.card) (hu : S.card ≤ 1) :
    ∀ a, SelectedSupport p (syndromeTarget C.toAddSubgroup) ((d.select S).ket a) := by
  rw [select, dite_eq_left (card_pos.mp h), ite_eq_left (show S.card = 1 by omega)]
  exact d.support _

theorem select_one (g : G) : d.select {g} = d.single g := by
  have hn := singleton_nonempty g
  rw [select, dite_eq_left hn, ite_eq_left (card_singleton g), mem_singleton.mp hn.choose_spec]

end SourceTable

namespace TwoBlockSumBoundary.PolynomialFrame

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {G : Bool → Type}
  {A : Type} [DecidableEq A] {R : Type}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

def targetCode (b : Bool) : LinearCode (ZMod p) I :=
  reedSolomon f.points ((if b then 2 * f.degree else f.degree) + 1)

/-- One separate table for each block, frame and physical copy. -/
structure Workshop (w : Waits I p) (G : Bool → Type) where
  sources : Bool → (b : Bool) → I → SourceTable (f.targetCode b) (G b)
  reserves : Bool → Bool → Source I p
  rest : f.Devices w

variable [∀ b, Fintype (G b)] (c : f.SuppliedClock w G ↪ A) (F : Finset A)
  (d : f.Workshop w G)

def ready (j b : Bool) (i : I) : Source I p :=
  (d.sources j b i).select (hits (sourcePart c j b i) F)

def NoDouble : Prop := ∀ j b i, (hits (sourcePart c j b i) F).card ≤ 1

theorem ready_quality (h : f.NoDouble c F) (j b : Bool) :
    Quality (f.ready c F d j b) (f.targetCode b) (copies c F j b) := by
  constructor
  · intro i hi
    have hh : ¬ 0 < (hits (sourcePart c j b i) F).card :=
      fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩)
    rw [ready, SourceTable.select_clean _ hh]
    exact (d.sources j b i).ideal
  · intro i hi
    exact (d.sources j b i).select_support (mem_filter.mp hi).2 (h j b i)

def preparedFront (j : Bool) :=
  (f.front (bodyPart c) F d.rest j).supplied (f.ready c F d j false)
    (f.ready c F d j true) (d.reserves j false) (d.reserves j true) f.weights

theorem preparedFront_tp (j : Bool) : (f.preparedFront c F d j).IsTP :=
  DrawFront.supplied_tp _ _ _ _ _ _

set_option maxHeartbeats 1000000 in
-- Reduce both dependent target codes at the hardware-selected frame.
theorem preparedFront_mem (h : f.NoDouble c F) (j : Bool)
    (a : (f.preparedFront c F d j).Index) :
    (f.preparedFront c F d j).op a ∈
      blockSpace (f.schedule w j) f.weights (paid c F j) :=
  DrawFront.supplied_mem (f.front (bodyPart c) F d.rest j) _ _ _ _ _
    (f.ready_quality c F d h j false)
    (f.ready_quality c F d h j true) a

/-- The issued physical circuit, including its initial resource
states and both final work records, before the next fault window. -/
def issued : KrausFamily W W :=
  let P := f.transversal (bodyPart c) F d.rest
  (KrausFamily.mk P.Outcome P.operator).comp
    (together (f.preparedFront c F d false) (f.preparedFront c F d true))

theorem issued_tp : (f.issued c F d).IsTP :=
  KrausFamily.IsTP.comp (f.transversal (bodyPart c) F d.rest).operator_complete
    (together_tp (f.preparedFront_tp c F d false) (f.preparedFront_tp c F d true))

/-- The fresh degree equals the actual number of marked occurrences
in this rectangle, even if the input already had full incoming weight. -/
theorem issued_tier [Finite R] (a : (f.issued c F d).Index)
    (hh : (hits c F).card ≤ f.budget) (h : f.NoDouble c F)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ tier f.budget (f.code ψ)) :
    onPair ((f.issued c F d).op a) u ∈
      tier (hits c F).card (f.code (sumLabels ψ)) := by
  let P := f.transversal (bodyPart c) F d.rest
  have hc : nativeSUMColumns P = sumDrawColumns (bodyPart c) F :=
    native_columns_from_pairedClock _ F P (d.rest.gate.marked _ _)
  have he := paid_le c F
  have hdeg : paid c F false + paid c F true ≤ f.budget := by omega
  have hv := f.coupled_tier (f.preparedFront_mem c F d h false a.2.1)
    (f.preparedFront_mem c F d h true a.2.2) hdeg ψ hu
  let K := together (f.preparedFront c F d false) (f.preparedFront c F d true)
  change onPair (P.operator a.1 * K.op a.2) u ∈ _
  rw [onPair_mul]
  apply tier_induction hv
  intro D hd v hv'
  have hs := nativeSUM_encoded_mem P (fullSchedule I).order_nodup (fullSchedule I).all_lanes
    f.points f.nz f.degree D ψ hv' a.1
  apply mem_tier _ hs
  rw [hc]
  exact (card_union_le _ _).trans ((Nat.add_le_add hd le_rfl).trans he)

end TwoBlockSumBoundary.PolynomialFrame
end
end FTQCLean.AharonovBenOr
