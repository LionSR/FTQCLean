/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlockSimulation

/-!
# Level reduction with a spread budget

Gottesman's level reduction (Lemma 14.5, Theorem 14.6) assumes that a gadget with `s` faults
leaves at most `s` errors on each output block. The gadgets of Aharonov and Ben-Or for
polynomial codes do not have this property: one fault may leave errors on several sites of a
block (the library proves two such spreads, `FactorySimultaneousSpread` and
`RecoveryTargetPhaseWitness.native_phaseHalf_not_one_site`). Aharonov and Ben-Or instead take a
code that corrects many more errors than the number of faults they allow per rectangle. This file
proves level reduction in that setting, the **spread budget**: if every gadget with `s ≤ F`
faults leaves at most `c * s` errors, and the code corrects `t ≥ c * F` errors, then the
exRecs with at most `F` faults are correct. The malignant sets are the sets of `F + 1`
locations of an exRec, and the rate `q` becomes `A.choose (F + 1) * q ^ (F + 1)`.

## The model

* **Frames** (`ABOSpread.FrameCode`). The Pauli frame of a block is an element of an additive
  group `E` (for qudits of dimension `p`, a pair of vectors over `ZMod p`, in
  `FTQCLean.FT.AharonovBenOr.QuditSpreadProtocol`). A frame code has a stabilizer subgroup `V`,
  a normalizer subgroup `N ⊇ V` (the logical frames), a weight `wt` (the number of sites on which
  a frame acts) and a correction radius `t`: every logical frame of weight at most `2 t` is a
  stabilizer. A frame `e` is `r` errors away from the logical frame `l` (`FrameCode.Decodes`) if
  `e - l - f ∈ V` for some `f` of weight at most `r`; the ideal decoder `FrameCode.dec` returns
  such an `l` for `r = t`.
* **Circuits.** The circuit `C` is a circuit on `m` blocks as in
  `FTQCLean.FT.ExRec.MultiBlockSimulation` (`PauliFrame.MBGate`, whose wiring is reused):
  preparations of kinds `pk b`, one- and two-block gates `op i`, measurements of kinds `mk b`.
* **Protocol** (`ABOSpread.Protocol`). An EC gadget, preparation, gate and measurement gadgets
  given by their branches, output frames and faulty locations, with the **spread properties**
  for branches with `s ≤ F` faults: EC outputs are `c * s` errors away from a logical frame
  (ECCP), and keep the logical frame of an input `r` errors away when `r + c * s ≤ t` (ECRP);
  preparations are `c * s` errors away from a logical frame of the target; gate gadgets add at
  most `c * s` errors; measurements are correct when `r + c * s ≤ t`. The budget is `c * F ≤ t`.

## Main statements

* `ABOSpread.FrameCode.Decodes.sub_mem`: the decoded logical frame is unique.
* `ABOSpread.Protocol.opCorrect_of_good`: **Theorem 14.1 with a spread budget**, for one- and
  two-block gate exRecs with at most `F` faults, truncated or not.
* `ABOSpread.Protocol.exists_logFlip_eq`: **Lemma 14.5** with the criterion "more than `F`
  faults in the (truncated) exRec".
* `ABOSpread.Protocol.levelReduction`: an instance of the library's `LevelReduction`, with the
  malignant sets of a location all sets of `F + 1` locations of its exRec.
* `ABOSpread.Protocol.levelReduces`, `ABOSpread.Protocol.statDist_out_le`: rate
  `A.choose (F + 1) * q ^ (F + 1)` and one level of fault tolerance.

## Restrictions

As in `FTQCLean.FT.ExRec.MultiBlockSimulation`: one level (the circuit `FT(C)` is not again a
circuit of the same class), outcomes are the flips of the measurements with respect to the ideal
ones, which are meaningful when the ideal outcomes are deterministic (`Protocol.IsDeterministic`).

Source: D. Aharonov and M. Ben-Or, *Fault-tolerant quantum computation with constant error rate*,
SIAM J. Comput. 38 (2008), Sections 5 and 7 (sparse fault sets with a bounded spread);
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 16.2 (a survey of the Aharonov–Ben-Or construction), Definitions 14.2–14.6,
Theorem 14.1, Lemma 14.5, Procedure 14.1, Theorem 14.6, eq. (14.49).
-/

open Finset DagExRec PauliFrame PauliFrame.MBCircuit

namespace ABOSpread

/-! ### Frame codes -/

/-- **A frame code**: stabilizer frames `V`, logical frames `N ⊇ V`, a weight and a correction
radius `t` such that a logical frame of weight at most `2 t` is a stabilizer. -/
structure FrameCode (E : Type) [AddCommGroup E] where
  /-- The stabilizer frames. -/
  V : AddSubgroup E
  /-- The logical frames (the normalizer). -/
  N : AddSubgroup E
  V_le_N : V ≤ N
  /-- The number of sites on which a frame acts. -/
  wt : E → ℕ
  wt_zero : wt 0 = 0
  wt_add_le : ∀ a b, wt (a + b) ≤ wt a + wt b
  wt_neg : ∀ a, wt (-a) = wt a
  /-- The correction radius. -/
  t : ℕ
  dist : ∀ l ∈ N, wt l ≤ 2 * t → l ∈ V

namespace FrameCode

variable {E : Type} [AddCommGroup E] (C : FrameCode E)

theorem wt_sub_le (a b : E) : C.wt (a - b) ≤ C.wt a + C.wt b := by
  rw [sub_eq_add_neg]
  exact (C.wt_add_le _ _).trans (by rw [C.wt_neg])

/-- The frame `e` is at most `r` errors away from the logical frame `l`. -/
def Decodes (r : ℕ) (e l : E) : Prop :=
  l ∈ C.N ∧ ∃ f, C.wt f ≤ r ∧ e - l - f ∈ C.V

variable {C}

theorem Decodes.mono {r r' : ℕ} {e l : E} (h : C.Decodes r e l) (hr : r ≤ r') :
    C.Decodes r' e l :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1.trans hr, h.2.choose_spec.2⟩

/-- **Uniqueness of the decoded logical frame** within the correction radius. -/
theorem Decodes.sub_mem {r r' : ℕ} {e l l' : E} (h : C.Decodes r e l) (h' : C.Decodes r' e l')
    (hr : r + r' ≤ 2 * C.t) : l - l' ∈ C.V := by
  obtain ⟨hl, f, hf, hv⟩ := h
  obtain ⟨hl', f', hf', hv'⟩ := h'
  have hd : (e - l' - f') - (e - l - f) ∈ C.V := C.V.sub_mem hv' hv
  have hN : f - f' ∈ C.N := by
    have : f - f' = (e - l' - f') - (e - l - f) - (l - l') := by abel
    rw [this]
    exact C.N.sub_mem (C.V_le_N hd) (C.N.sub_mem hl hl')
  have hff : f - f' ∈ C.V := C.dist _ hN ((C.wt_sub_le f f').trans (by omega))
  have : l - l' = (e - l' - f') - (e - l - f) - (f - f') := by abel
  rw [this]
  exact C.V.sub_mem hd hff

/-- Changing the logical frame by a stabilizer. -/
theorem Decodes.of_sub_mem {r : ℕ} {e l l' : E} (h : C.Decodes r e l) (hl' : l' ∈ C.N)
    (hv : l - l' ∈ C.V) : C.Decodes r e l' := by
  obtain ⟨-, f, hf, he⟩ := h
  refine ⟨hl', f, hf, ?_⟩
  have : e - l' - f = (e - l - f) + (l - l') := by abel
  rw [this]
  exact C.V.add_mem he hv

/-- Adding an error of weight at most `s` (and a stabilizer) to the frame. -/
theorem Decodes.add {r s : ℕ} {e l g : E} (h : C.Decodes r e l) (hg : C.wt g ≤ s) :
    C.Decodes (r + s) (e + g) l := by
  obtain ⟨hl, f, hf, he⟩ := h
  refine ⟨hl, f + g, (C.wt_add_le f g).trans (by omega), ?_⟩
  have : e + g - l - (f + g) = e - l - f := by abel
  rw [this]
  exact he

theorem Decodes.add_stab {r : ℕ} {e l v : E} (h : C.Decodes r e l) (hv : v ∈ C.V) :
    C.Decodes r (e + v) l := by
  obtain ⟨hl, f, hf, he⟩ := h
  refine ⟨hl, f, hf, ?_⟩
  have : e + v - l - f = (e - l - f) + v := by abel
  rw [this]
  exact C.V.add_mem he hv

variable (C)

open Classical in
/-- **The ideal decoder**: a logical frame within `t` errors of `e` (and `0` if there is none). -/
noncomputable def dec (e : E) : E :=
  if h : ∃ l, C.Decodes C.t e l then h.choose else 0

theorem dec_mem (e : E) : C.dec e ∈ C.N := by
  unfold dec
  split_ifs with h
  · exact h.choose_spec.1
  · exact C.N.zero_mem

variable {C}

/-- The ideal decoder returns the logical frame of a frame within `t` errors of it. -/
theorem Decodes.dec_sub_mem {r : ℕ} {e l : E} (h : C.Decodes r e l) (hr : r ≤ C.t) :
    C.dec e - l ∈ C.V := by
  have hex : ∃ l, C.Decodes C.t e l := ⟨l, h.mono hr⟩
  have hd : C.dec e = hex.choose := by
    unfold dec
    rw [dite_eq_left hex]
  rw [hd]
  exact hex.choose_spec.sub_mem h (by omega)

end FrameCode

/-! ### Protocols with a spread budget -/

/-- **A located multi-block protocol with a spread budget**: an EC gadget, preparation gadgets of
kinds `Pk`, one- and two-block gate gadgets of labels `G₁`, `G₂` and measurement gadgets of kinds
`Mk`, each given by its branches, its output (frames or a measured flip in `M`) and the faulty
locations of a branch (in `Le`, `Lp`, `L₁`, `L₂`, `Lm`). Every branch with `s ≤ F` faults
spreads to at most `c * s` errors, and the code corrects `t ≥ c * F` errors. -/
structure Protocol (E : Type) [AddCommGroup E] (C : FrameCode E) (M : Type) [AddCommGroup M]
    (Pk Mk G₁ G₂ Le Lp L₁ L₂ Lm : Type) where
  /-- The spread of one fault. -/
  c : ℕ
  /-- The number of faults allowed in an exRec. -/
  F : ℕ
  budget : c * F ≤ C.t
  /-- The branches of the EC gadget. -/
  BrE : Type
  ecOut : E → BrE → E
  ecSupp : BrE → Finset Le
  /-- The branches of the preparation gadgets. -/
  BrP : Type
  prepOut : Pk → BrP → E
  prepSupp : BrP → Finset Lp
  /-- The logical frames of the prepared states that act trivially on them. -/
  target : Pk → AddSubgroup E
  V_le_target : ∀ k, C.V ≤ target k
  target_le_N : ∀ k, target k ≤ C.N
  /-- The branches of the one-block gate gadgets. -/
  Br₁ : Type
  act₁ : G₁ → E →+ E
  g₁Out : G₁ → E → Br₁ → E
  g₁Supp : Br₁ → Finset L₁
  /-- The branches of the two-block gate gadgets. -/
  Br₂ : Type
  act₂ : G₂ → E × E →+ E × E
  g₂Out : G₂ → E × E → Br₂ → E × E
  g₂Supp : Br₂ → Finset L₂
  /-- The branches of the measurement gadgets. -/
  BrM : Type
  /-- The flip of the logical measurement caused by a logical frame. -/
  measF : Mk → E →+ M
  measOut : Mk → E → BrM → M
  measSupp : BrM → Finset Lm
  act₁_V : ∀ g v, v ∈ C.V → act₁ g v ∈ C.V
  act₁_N : ∀ g v, v ∈ C.N → act₁ g v ∈ C.N
  act₂_V : ∀ g (v : E × E), v.1 ∈ C.V → v.2 ∈ C.V → (act₂ g v).1 ∈ C.V ∧ (act₂ g v).2 ∈ C.V
  act₂_N : ∀ g (v : E × E), v.1 ∈ C.N → v.2 ∈ C.N → (act₂ g v).1 ∈ C.N ∧ (act₂ g v).2 ∈ C.N
  measF_V : ∀ k v, v ∈ C.V → measF k v = 0
  /-- ECCP with a spread budget. -/
  ec_cp : ∀ e φ, #(ecSupp φ) ≤ F → ∃ l, C.Decodes (c * #(ecSupp φ)) (ecOut e φ) l
  /-- ECRP with a spread budget. -/
  ec_rp : ∀ e φ r l, C.Decodes r e l → #(ecSupp φ) ≤ F → r + c * #(ecSupp φ) ≤ C.t →
    C.Decodes (c * #(ecSupp φ)) (ecOut e φ) l
  /-- PPP and PCP with a spread budget. -/
  prep_ok : ∀ k φ, #(prepSupp φ) ≤ F →
    ∃ τ ∈ target k, C.Decodes (c * #(prepSupp φ)) (prepOut k φ) τ
  /-- GPP and GCP of the one-block gates with a spread budget. -/
  g₁_ok : ∀ g e φ r l, C.Decodes r e l → #(g₁Supp φ) ≤ F →
    C.Decodes (r + c * #(g₁Supp φ)) (g₁Out g e φ) (act₁ g l)
  /-- GPP and GCP of the two-block gates with a spread budget. -/
  g₂_ok : ∀ g (e : E × E) φ r₁ r₂ (l : E × E), C.Decodes r₁ e.1 l.1 → C.Decodes r₂ e.2 l.2 →
    #(g₂Supp φ) ≤ F →
    C.Decodes (r₁ + r₂ + c * #(g₂Supp φ)) (g₂Out g e φ).1 (act₂ g l).1 ∧
      C.Decodes (r₁ + r₂ + c * #(g₂Supp φ)) (g₂Out g e φ).2 (act₂ g l).2
  /-- MCP with a spread budget. -/
  meas_ok : ∀ k e φ r l, C.Decodes r e l → #(measSupp φ) ≤ F → r + c * #(measSupp φ) ≤ C.t →
    measOut k e φ = measF k l

namespace Protocol

variable {E : Type} [AddCommGroup E] {C : FrameCode E} {M : Type} [AddCommGroup M]
  {Pk Mk G₁ G₂ Le Lp L₁ L₂ Lm : Type} (P : Protocol E C M Pk Mk G₁ G₂ Le Lp L₁ L₂ Lm)

/-- The output of a trailing EC gadget that is removed when `c` holds. -/
def optOut (c : Bool) (e : E) (φ : P.BrE) : E :=
  if c then e else P.ecOut e φ

/-- The faults of a trailing EC gadget that is removed when `c` holds. -/
def optFaults (c : Bool) (φ : P.BrE) : ℕ :=
  if c then 0 else #(P.ecSupp φ)

/-! #### Theorem 14.1 with a spread budget -/

/-- ECRP or nothing: a trailing EC gadget that may be removed keeps the logical frame and leaves
its input radius `r` or `c * s`. -/
theorem decodes_optOut (cut : Bool) {e l : E} {r : ℕ} (φ : P.BrE) (h : C.Decodes r e l)
    (hF : P.optFaults cut φ ≤ P.F) (hr : r + P.c * P.optFaults cut φ ≤ C.t) :
    C.Decodes C.t (P.optOut cut e φ) l := by
  unfold optOut
  unfold optFaults at hF hr
  cases cut
  · exact (P.ec_rp e φ r l h hF hr).mono (by simpa using (Nat.le_add_left _ _).trans hr)
  · exact h.mono (by simpa using hr)

/-- **Theorem 14.1 for a preparation exRec** with a spread budget. -/
theorem prepCorrect (k : Pk) (cut : Bool) (φ : P.BrP) (ψ : P.BrE)
    (hgood : #(P.prepSupp φ) + P.optFaults cut ψ ≤ P.F) :
    C.dec (P.optOut cut (P.prepOut k φ) ψ) ∈ P.target k := by
  obtain ⟨τ, hτ, hd⟩ := P.prep_ok k φ (by omega)
  have hc : P.c * (#(P.prepSupp φ) + P.optFaults cut ψ) ≤ C.t :=
    (Nat.mul_le_mul_left _ hgood).trans P.budget
  have h := P.decodes_optOut cut ψ hd (by omega) (by rw [Nat.mul_add] at hc; exact hc)
  have hv := h.dec_sub_mem le_rfl
  have : C.dec (P.optOut cut (P.prepOut k φ) ψ) =
      (C.dec (P.optOut cut (P.prepOut k φ) ψ) - τ) + τ := by abel
  rw [this]
  exact (P.target k).add_mem (P.V_le_target k hv) hτ

/-- **Theorem 14.1 for a one-block gate exRec** with a spread budget. -/
theorem gate₁Correct (g : G₁) (cut : Bool) (x : E) (ψ θ : P.BrE) (φ : P.Br₁)
    (hgood : #(P.ecSupp ψ) + #(P.g₁Supp φ) + P.optFaults cut θ ≤ P.F) :
    C.dec (P.optOut cut (P.g₁Out g (P.ecOut x ψ) φ) θ) - P.act₁ g (C.dec (P.ecOut x ψ)) ∈ C.V := by
  have hc : P.c * (#(P.ecSupp ψ) + #(P.g₁Supp φ) + P.optFaults cut θ) ≤ C.t :=
    (Nat.mul_le_mul_left _ hgood).trans P.budget
  rw [Nat.mul_add, Nat.mul_add] at hc
  obtain ⟨l, hl⟩ := P.ec_cp x ψ (by omega)
  have hg := P.g₁_ok g _ φ _ l hl (by omega)
  have ht := P.decodes_optOut cut θ hg (by omega) (by omega)
  have h1 := ht.dec_sub_mem le_rfl
  have h2 := hl.dec_sub_mem (by omega)
  have h3 := P.act₁_V g _ h2
  rw [map_sub] at h3
  have : C.dec (P.optOut cut (P.g₁Out g (P.ecOut x ψ) φ) θ) - P.act₁ g (C.dec (P.ecOut x ψ)) =
      (C.dec (P.optOut cut (P.g₁Out g (P.ecOut x ψ) φ) θ) - P.act₁ g l) -
        (P.act₁ g (C.dec (P.ecOut x ψ)) - P.act₁ g l) := by abel
  rw [this]
  exact C.V.sub_mem h1 h3

/-- **Theorem 14.1 for a two-block gate exRec** with a spread budget. -/
theorem gate₂Correct (g : G₂) (cut₁ cut₂ : Bool) (x₁ x₂ : E) (ψ₁ ψ₂ θ₁ θ₂ : P.BrE) (φ : P.Br₂)
    (hgood : #(P.ecSupp ψ₁) + #(P.ecSupp ψ₂) + #(P.g₂Supp φ) + P.optFaults cut₁ θ₁ +
      P.optFaults cut₂ θ₂ ≤ P.F) :
    C.dec (P.optOut cut₁ (P.g₂Out g (P.ecOut x₁ ψ₁, P.ecOut x₂ ψ₂) φ).1 θ₁) -
        (P.act₂ g (C.dec (P.ecOut x₁ ψ₁), C.dec (P.ecOut x₂ ψ₂))).1 ∈ C.V ∧
      C.dec (P.optOut cut₂ (P.g₂Out g (P.ecOut x₁ ψ₁, P.ecOut x₂ ψ₂) φ).2 θ₂) -
        (P.act₂ g (C.dec (P.ecOut x₁ ψ₁), C.dec (P.ecOut x₂ ψ₂))).2 ∈ C.V := by
  have hc : P.c * (#(P.ecSupp ψ₁) + #(P.ecSupp ψ₂) + #(P.g₂Supp φ) + P.optFaults cut₁ θ₁ +
      P.optFaults cut₂ θ₂) ≤ C.t := (Nat.mul_le_mul_left _ hgood).trans P.budget
  simp only [Nat.mul_add] at hc
  obtain ⟨l₁, hl₁⟩ := P.ec_cp x₁ ψ₁ (by omega)
  obtain ⟨l₂, hl₂⟩ := P.ec_cp x₂ ψ₂ (by omega)
  have hg := P.g₂_ok g (P.ecOut x₁ ψ₁, P.ecOut x₂ ψ₂) φ _ _ (l₁, l₂) hl₁ hl₂ (by omega)
  have hd₁ := hl₁.dec_sub_mem (by omega)
  have hd₂ := hl₂.dec_sub_mem (by omega)
  have hV := P.act₂_V g (C.dec (P.ecOut x₁ ψ₁) - l₁, C.dec (P.ecOut x₂ ψ₂) - l₂) hd₁ hd₂
  have hsub : (C.dec (P.ecOut x₁ ψ₁) - l₁, C.dec (P.ecOut x₂ ψ₂) - l₂) =
      (C.dec (P.ecOut x₁ ψ₁), C.dec (P.ecOut x₂ ψ₂)) - (l₁, l₂) := rfl
  rw [hsub, map_sub] at hV
  constructor
  · have ht := P.decodes_optOut cut₁ θ₁ hg.1 (by omega) (by omega)
    have h1 := ht.dec_sub_mem le_rfl
    have : C.dec (P.optOut cut₁ (P.g₂Out g (P.ecOut x₁ ψ₁, P.ecOut x₂ ψ₂) φ).1 θ₁) -
        (P.act₂ g (C.dec (P.ecOut x₁ ψ₁), C.dec (P.ecOut x₂ ψ₂))).1 =
        (C.dec (P.optOut cut₁ (P.g₂Out g (P.ecOut x₁ ψ₁, P.ecOut x₂ ψ₂) φ).1 θ₁) -
          (P.act₂ g (l₁, l₂)).1) -
        ((P.act₂ g (C.dec (P.ecOut x₁ ψ₁), C.dec (P.ecOut x₂ ψ₂))).1 - (P.act₂ g (l₁, l₂)).1) :=
      by abel
    rw [this]
    exact C.V.sub_mem h1 hV.1
  · have ht := P.decodes_optOut cut₂ θ₂ hg.2 (by omega) (by omega)
    have h1 := ht.dec_sub_mem le_rfl
    have : C.dec (P.optOut cut₂ (P.g₂Out g (P.ecOut x₁ ψ₁, P.ecOut x₂ ψ₂) φ).2 θ₂) -
        (P.act₂ g (C.dec (P.ecOut x₁ ψ₁), C.dec (P.ecOut x₂ ψ₂))).2 =
        (C.dec (P.optOut cut₂ (P.g₂Out g (P.ecOut x₁ ψ₁, P.ecOut x₂ ψ₂) φ).2 θ₂) -
          (P.act₂ g (l₁, l₂)).2) -
        ((P.act₂ g (C.dec (P.ecOut x₁ ψ₁), C.dec (P.ecOut x₂ ψ₂))).2 - (P.act₂ g (l₁, l₂)).2) :=
      by abel
    rw [this]
    exact C.V.sub_mem h1 hV.2

/-- **Theorem 14.1 for a measurement exRec** with a spread budget. -/
theorem measCorrect (k : Mk) (x : E) (ψ : P.BrE) (φ : P.BrM)
    (hgood : #(P.ecSupp ψ) + #(P.measSupp φ) ≤ P.F) :
    P.measOut k (P.ecOut x ψ) φ = P.measF k (C.dec (P.ecOut x ψ)) := by
  have hc : P.c * (#(P.ecSupp ψ) + #(P.measSupp φ)) ≤ C.t :=
    (Nat.mul_le_mul_left _ hgood).trans P.budget
  rw [Nat.mul_add] at hc
  obtain ⟨l, hl⟩ := P.ec_cp x ψ (by omega)
  rw [P.meas_ok k _ φ _ l hl (by omega) hc]
  have h := P.measF_V k _ (hl.dec_sub_mem (by omega))
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-! #### The gadget of a gate of the circuit -/

section Gate

variable {m : ℕ}

/-- The branch type of the gadget of a gate. -/
def GateBr : MBGate m G₁ G₂ → Type
  | .one _ _ => P.Br₁
  | .two _ _ _ _ => P.Br₂

/-- The output frames of the gadget of a gate on the input frames `s` of all blocks, on a block
it acts on. -/
def opOut : (o : MBGate m G₁ G₂) → P.GateBr o → (Fin m → E) → Fin m → E
  | .one g b₀, φ, s, _ => P.g₁Out g (s b₀) φ
  | .two g b₁ b₂ _, φ, s, b =>
    if b = b₁ then (P.g₂Out g (s b₁, s b₂) φ).1 else (P.g₂Out g (s b₁, s b₂) φ).2

/-- The faulty locations of the gadget of a gate. -/
def opSupp : (o : MBGate m G₁ G₂) → P.GateBr o →
    Finset (o.locTy (fun _ : G₁ => L₁) (fun _ : G₂ => L₂))
  | .one _ _, φ => P.g₁Supp φ
  | .two _ _ _ _, φ => P.g₂Supp φ

/-- The action of a logical gate on the logical frames of all blocks. -/
def opActFun : MBGate m G₁ G₂ → (Fin m → E) → Fin m → E
  | .one g b₀, s, b => if b = b₀ then P.act₁ g (s b₀) else s b
  | .two g b₁ b₂ _, s, b =>
    if b = b₁ then (P.act₂ g (s b₁, s b₂)).1 else if b = b₂ then (P.act₂ g (s b₁, s b₂)).2
    else s b

/-- The action of a logical gate on the logical frames of all blocks, as an additive map. -/
def opAct (o : MBGate m G₁ G₂) : (Fin m → E) →+ (Fin m → E) where
  toFun := P.opActFun o
  map_zero' := by
    funext b
    cases o with
    | one g b₀ => simp only [opActFun, Pi.zero_apply, map_zero, ite_self]
    | two g b₁ b₂ _ =>
      simp only [opActFun, Pi.zero_apply, Prod.mk_zero_zero, map_zero, Prod.fst_zero,
        Prod.snd_zero, ite_self]
  map_add' s s' := by
    funext b
    cases o with
    | one g b₀ =>
      simp only [opActFun, Pi.add_apply, map_add]
      split_ifs <;> rfl
    | two g b₁ b₂ _ =>
      simp only [opActFun, Pi.add_apply]
      rw [show (s b₁ + s' b₁, s b₂ + s' b₂) = (s b₁, s b₂) + (s' b₁, s' b₂) from rfl, map_add]
      split_ifs <;> rfl

theorem opAct_apply (o : MBGate m G₁ G₂) (s : Fin m → E) (b : Fin m) :
    P.opAct o s b = P.opActFun o s b :=
  rfl

theorem opAct_of_not_acts {o : MBGate m G₁ G₂} {b : Fin m} (hb : ¬ o.acts b = true)
    (s : Fin m → E) : P.opAct o s b = s b := by
  rw [opAct_apply]
  cases o with
  | one g b₀ =>
    simp only [MBGate.acts, decide_eq_true_eq] at hb
    simp [opActFun, hb]
  | two g b₁ b₂ _ =>
    simp only [MBGate.acts, Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
    simp [opActFun, hb.1, hb.2]

theorem opAct_congr {o : MBGate m G₁ G₂} {s s' : Fin m → E}
    (h : ∀ b, o.acts b = true → s b = s' b) {b : Fin m} (hb : o.acts b = true) :
    P.opAct o s b = P.opAct o s' b := by
  rw [opAct_apply, opAct_apply]
  cases o with
  | one g b₀ =>
    have h0 := h b₀ (by simp [MBGate.acts])
    have hb0 : b = b₀ := by simpa [MBGate.acts] using hb
    subst hb0
    simp only [opActFun, h0, ↓reduceIte]
  | two g b₁ b₂ _ =>
    have h1 := h b₁ (by simp [MBGate.acts])
    have h2 := h b₂ (by simp [MBGate.acts])
    have hb' : b = b₁ ∨ b = b₂ := by simpa [MBGate.acts] using hb
    rcases hb' with rfl | rfl <;> simp only [opActFun, h1, h2]

theorem opAct_mem (o : MBGate m G₁ G₂) {s : Fin m → E} (hs : ∀ b, s b ∈ C.V) (b : Fin m) :
    P.opAct o s b ∈ C.V := by
  rw [opAct_apply]
  cases o with
  | one g b₀ =>
    simp only [opActFun]
    split_ifs
    · exact P.act₁_V g _ (hs b₀)
    · exact hs b
  | two g b₁ b₂ _ =>
    simp only [opActFun]
    have := P.act₂_V g (s b₁, s b₂) (hs b₁) (hs b₂)
    split_ifs
    · exact this.1
    · exact this.2
    · exact hs b

theorem opAct_memN (o : MBGate m G₁ G₂) {s : Fin m → E} (hs : ∀ b, s b ∈ C.N) (b : Fin m) :
    P.opAct o s b ∈ C.N := by
  rw [opAct_apply]
  cases o with
  | one g b₀ =>
    simp only [opActFun]
    split_ifs
    · exact P.act₁_N g _ (hs b₀)
    · exact hs b
  | two g b₁ b₂ _ =>
    simp only [opActFun]
    have := P.act₂_N g (s b₁, s b₂) (hs b₁) (hs b₂)
    split_ifs
    · exact this.1
    · exact this.2
    · exact hs b

/-- **Theorem 14.1 with a spread budget for the exRec of a gate** of the circuit, one- or
two-block, truncated or not: with at most `F` faults in the leading ECs (input frames `x`,
branches `ψ`), the gate gadget and the trailing ECs that are present (removed where `cut` holds,
branches `θ`), the decoded output is the logical gate applied to the decoded inputs. -/
theorem opCorrect_of_good (o : MBGate m G₁ G₂) (φ : P.GateBr o) (x : Fin m → E)
    (ψ θ : Fin m → P.BrE) (cut : Fin m → Bool)
    (hgood : ∑ b ∈ o.blocks, #(P.ecSupp (ψ b)) + #(P.opSupp o φ) +
      ∑ b ∈ o.blocks, P.optFaults (cut b) (θ b) ≤ P.F) {b : Fin m} (hb : o.acts b = true) :
    C.dec (P.optOut (cut b) (P.opOut o φ (fun b' => P.ecOut (x b') (ψ b')) b) (θ b)) -
      P.opAct o (fun b' => C.dec (P.ecOut (x b') (ψ b'))) b ∈ C.V := by
  cases o with
  | one g b₀ =>
    have hb0 : b = b₀ := by simpa [MBGate.acts] using hb
    subst hb0
    have hbl : (MBGate.one g b : MBGate m G₁ G₂).blocks = {b} := by
      ext b'
      simp [MBGate.mem_blocks, MBGate.acts]
    rw [hbl, sum_singleton, sum_singleton] at hgood
    rw [opAct_apply]
    simp only [opOut, opActFun, ↓reduceIte]
    exact P.gate₁Correct g (cut b) (x b) (ψ b) (θ b) φ hgood
  | two g b₁ b₂ hne =>
    have hbl : (MBGate.two g b₁ b₂ hne : MBGate m G₁ G₂).blocks = {b₁, b₂} := by
      ext b'
      simp [MBGate.mem_blocks, MBGate.acts]
    rw [hbl, sum_pair hne, sum_pair hne] at hgood
    have hs : #(P.opSupp (MBGate.two g b₁ b₂ hne) φ) = #(P.g₂Supp φ) := rfl
    have h := P.gate₂Correct g (cut b₁) (cut b₂) (x b₁) (x b₂) (ψ b₁) (ψ b₂) (θ b₁) (θ b₂) φ
      (by omega)
    rw [opAct_apply]
    have hb' : b = b₁ ∨ b = b₂ := by simpa [MBGate.acts] using hb
    rcases hb' with rfl | rfl
    · simp only [opOut, opActFun, ↓reduceIte]
      exact h.1
    · simp only [opOut, opActFun, Ne.symm hne, ↓reduceIte]
      exact h.2

end Gate

/-! #### The noisy fault-tolerant simulation -/

variable {m n : ℕ} (pk : Fin m → Pk) (op : Fin n → MBGate m G₁ G₂) (mk : Fin m → Mk)

/-- The physical locations of `FT(C)`. -/
abbrev Sites (Le Lp L₁ L₂ Lm : Type) : Type :=
  MBCircuit.Sites op Le Lp Lm (fun _ : G₁ => L₁) (fun _ : G₂ => L₂)

/-- A branch of `FT(C)`: a branch of every gadget. -/
structure Branches where
  /-- The branch of the preparation of every block. -/
  prep : Fin m → P.BrP
  /-- The branch of the EC gadget of every link. -/
  ec : Link op → P.BrE
  /-- The branch of the gadget of every gate. -/
  gate : (i : Fin n) → P.GateBr (op i)
  /-- The branch of the measurement of every block. -/
  meas : Fin m → P.BrM

variable {P op}

/-- The frames of the blocks after the time step `r` (after the EC gadgets). -/
def Branches.st (br : P.Branches op) : ℕ → Fin m → E
  | 0, b => P.ecOut (P.prepOut (pk b) (br.prep b)) (br.ec (Sum.inl b))
  | r + 1, b =>
    if h : r < n then
      if hb : (op ⟨r, h⟩).acts b = true then
        P.ecOut (P.opOut (op ⟨r, h⟩) (br.gate ⟨r, h⟩) (br.st r) b)
          (br.ec (Sum.inr ⟨(⟨r, h⟩, b), hb⟩))
      else br.st r b
    else br.st r b

/-- The frame entering the EC gadget of a link. -/
def Branches.inFrame (br : P.Branches op) : Link op → E
  | Sum.inl b => P.prepOut (pk b) (br.prep b)
  | Sum.inr p => P.opOut (op p.val.1) (br.gate p.val.1) (br.st pk p.val.1.val) p.val.2

/-- The frame leaving the EC gadget of a link. -/
def Branches.outFrame (br : P.Branches op) (k : Link op) : E :=
  P.ecOut (br.inFrame pk k) (br.ec k)

theorem Branches.st_eq (br : P.Branches op) (b : Fin m) (r : ℕ) :
    br.st pk r b = br.outFrame pk (lastLink op b r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases h : r < n
    · by_cases hb : (op ⟨r, h⟩).acts b = true
      · rw [lastLink_succ_of_acts op b h hb, Branches.st, dite_eq_left h, dite_eq_left hb]
        rfl
      · rw [lastLink_succ_of_not_acts op b h hb, Branches.st, dite_eq_left h,
          dite_eq_right hb, ih]
    · rw [lastLink_succ_of_le op b (by omega), Branches.st, dite_eq_right h, ih]

/-- The outcome flips of `FT(C)`. -/
def Branches.flip (br : P.Branches op) (b : Fin m) : M :=
  P.measOut (mk b) (br.st pk n b) (br.meas b)

/-- The branch is confined to the fault path `Φ`. -/
def Branches.Confined (br : P.Branches op) (Φ : Finset (Sites op Le Lp L₁ L₂ Lm)) : Prop :=
  (∀ b, ∀ a ∈ P.prepSupp (br.prep b),
    (Site.gad (Lg := locTy op Lp Lm (fun _ : G₁ => L₁) (fun _ : G₂ => L₂)) (MBLoc.prep b) a :
      Sites op Le Lp L₁ L₂ Lm) ∈ Φ) ∧
  (∀ k, ∀ a ∈ P.ecSupp (br.ec k), (Site.ec k a : Sites op Le Lp L₁ L₂ Lm) ∈ Φ) ∧
  (∀ i, ∀ a ∈ P.opSupp (op i) (br.gate i),
    (Site.gad (Lg := locTy op Lp Lm (fun _ : G₁ => L₁) (fun _ : G₂ => L₂)) (MBLoc.gate i) a :
      Sites op Le Lp L₁ L₂ Lm) ∈ Φ) ∧
  (∀ b, ∀ a ∈ P.measSupp (br.meas b),
    (Site.gad (Lg := locTy op Lp Lm (fun _ : G₁ => L₁) (fun _ : G₂ => L₂)) (MBLoc.meas b) a :
      Sites op Le Lp L₁ L₂ Lm) ∈ Φ)

/-! #### The noisy logical circuit -/

variable (C M op) in
/-- The faults of the logical circuit: a logical error after every faulty preparation or gate
on each of its output links, and the flip of every faulty measurement. -/
structure LogicalFaults where
  /-- The logical error on an output link of a faulty location. -/
  frame : Link op → E
  frame_mem : ∀ k, frame k ∈ C.N
  /-- The outcome flip of a faulty measurement. -/
  bit : Fin m → M

variable (P op)

/-- The logical frames of the blocks of the noisy logical circuit `C` after the time step `r`:
a faulty location acts ideally and is followed by the logical error `o.frame`. -/
def logFrame (B : Finset (MBLoc m n)) (o : LogicalFaults C M op) : ℕ → Fin m → E
  | 0, b => if MBLoc.prep b ∈ B then o.frame (Sum.inl b) else 0
  | r + 1, b =>
    if h : r < n then
      if hb : (op ⟨r, h⟩).acts b = true then
        P.opAct (op ⟨r, h⟩) (logFrame B o r) b +
          if (MBLoc.gate ⟨r, h⟩ : MBLoc m n) ∈ B then o.frame (Sum.inr ⟨(⟨r, h⟩, b), hb⟩)
          else 0
      else logFrame B o r b
    else logFrame B o r b

/-- The outcome flips of the noisy logical circuit. -/
def logFlip (B : Finset (MBLoc m n)) (o : LogicalFaults C M op) (b : Fin m) : M :=
  if (MBLoc.meas b : MBLoc m n) ∈ B then o.bit b else P.measF (mk b) (P.logFrame op B o n b)

theorem logFrame_empty (o : LogicalFaults C M op) : ∀ r, P.logFrame op ∅ o r = 0 := by
  intro r
  induction r with
  | zero =>
    funext b
    simp [logFrame]
  | succ r ih =>
    funext b
    unfold logFrame
    rw [ih]
    split_ifs <;> simp_all

theorem logFlip_empty (o : LogicalFaults C M op) : P.logFlip op mk ∅ o = 0 := by
  funext b
  simp [logFlip, logFrame_empty]

/-- The logical action of the first `r` time steps of `C`. -/
def compAct : ℕ → ((Fin m → E) →+ (Fin m → E))
  | 0 => AddMonoidHom.id _
  | r + 1 => if h : r < n then (P.opAct (op ⟨r, h⟩)).comp (compAct r) else compAct r

theorem compAct_succ {r : ℕ} (h : r < n) (v : Fin m → E) :
    P.compAct op (r + 1) v = P.opAct (op ⟨r, h⟩) (P.compAct op r v) := by
  rw [compAct, dite_eq_left h]
  rfl

/-- **The ideal outcomes of `C` are deterministic**: the logical frames of the prepared states
that act trivially on them do not flip any measurement after the gates of `C`. -/
def IsDeterministic : Prop :=
  ∀ τ : Fin m → E, (∀ b, τ b ∈ P.target (pk b)) → ∀ b,
    P.measF (mk b) (P.compAct op n τ b) = 0

/-! #### Lemma 14.5 -/

section Lemma145

variable {P op}

/-- Whether the trailing EC on the link `k` is removed from the exRec of its producer: its
consumer is bad (more than `F` faults, Procedure 14.1). -/
def linkCut (Φ : Finset (Sites op Le Lp L₁ L₂ Lm)) (k : Link op) : Bool :=
  (wiring op).flagBy (Wiring.countBad P.F) Φ k.cons

/-- The logical frame carried by the link `k`: the ideal decoder after the EC gadget of the link,
or before it when the consumer of the link is bad. -/
noncomputable def logical (Φ : Finset (Sites op Le Lp L₁ L₂ Lm)) (br : P.Branches op)
    (k : Link op) : E :=
  C.dec (P.optOut (P.linkCut Φ k) (br.inFrame pk k) (br.ec k))

/-- The logical frames of the blocks after the time step `r`. -/
noncomputable def logL (Φ : Finset (Sites op Le Lp L₁ L₂ Lm)) (br : P.Branches op) (r : ℕ)
    (b : Fin m) : E :=
  P.logical pk Φ br (lastLink op b r)

theorem logical_of_notMem {Φ : Finset (Sites op Le Lp L₁ L₂ Lm)} {br : P.Branches op}
    {k : Link op} (h : k.cons ∉ (wiring op).bad P.F Φ) :
    P.logical pk Φ br k = C.dec (br.outFrame pk k) := by
  have hc : P.linkCut Φ k = false := by
    rw [Wiring.mem_badBy_iff_flagBy] at h
    simpa [linkCut] using h
  rw [logical, hc]
  rfl

/-- The faults of the logical circuit read off a branch of `FT(C)`. -/
noncomputable def logicalFaults (Φ : Finset (Sites op Le Lp L₁ L₂ Lm)) (br : P.Branches op) :
    LogicalFaults C M op where
  frame
    | Sum.inl b => P.logical pk Φ br (Sum.inl b)
    | Sum.inr p => P.logical pk Φ br (Sum.inr p) -
        P.opAct (op p.val.1) (P.logL pk Φ br p.val.1.val) p.val.2
  frame_mem
    | Sum.inl _ => C.dec_mem _
    | Sum.inr _ => C.N.sub_mem (C.dec_mem _) (P.opAct_memN _ (fun _ => C.dec_mem _) _)
  bit := br.flip pk mk

/-- **What the good exRecs provide in Lemma 14.5.** -/
structure GoodCorrect (Φ : Finset (Sites op Le Lp L₁ L₂ Lm)) (br : P.Branches op) : Prop where
  prep : ∀ b, (MBLoc.prep b : MBLoc m n) ∉ (wiring op).bad P.F Φ →
    P.logical pk Φ br (Sum.inl b) ∈ P.target (pk b)
  gate : ∀ i, (MBLoc.gate i : MBLoc m n) ∉ (wiring op).bad P.F Φ → ∀ b
    (hb : (op i).acts b = true), P.logical pk Φ br (Sum.inr ⟨(i, b), hb⟩) -
      P.opAct (op i) (fun b' => C.dec (br.st pk i.val b')) b ∈ C.V
  meas : ∀ b, (MBLoc.meas b : MBLoc m n) ∉ (wiring op).bad P.F Φ →
    br.flip pk mk b = P.measF (mk b) (C.dec (br.st pk n b))

/-- The logical frames of the prepared blocks: that of a good preparation, `0` after a bad one. -/
noncomputable def tau (Φ : Finset (Sites op Le Lp L₁ L₂ Lm)) (br : P.Branches op) (b : Fin m) :
    E :=
  if (MBLoc.prep b : MBLoc m n) ∈ (wiring op).bad P.F Φ then 0
  else P.logical pk Φ br (Sum.inl b)

variable {pk mk}

theorem tau_mem {Φ : Finset (Sites op Le Lp L₁ L₂ Lm)} {br : P.Branches op}
    (hok : P.GoodCorrect pk mk Φ br) (b : Fin m) : P.tau pk Φ br b ∈ P.target (pk b) := by
  unfold tau
  split_ifs with h
  · exact (P.target (pk b)).zero_mem
  · exact hok.prep b h

/-- **The invariant of Lemma 14.5.** -/
theorem invariant {Φ : Finset (Sites op Le Lp L₁ L₂ Lm)} {br : P.Branches op}
    (hok : P.GoodCorrect pk mk Φ br) : ∀ r, r ≤ n → ∀ b,
      P.logL pk Φ br r b - P.logFrame op ((wiring op).bad P.F Φ) (P.logicalFaults pk mk Φ br) r b -
        P.compAct op r (P.tau pk Φ br) b ∈ C.V := by
  intro r
  induction r with
  | zero =>
    intro _ b
    change P.logical pk Φ br (Sum.inl b) - (if (MBLoc.prep b : MBLoc m n) ∈ _ then
      P.logical pk Φ br (Sum.inl b) else 0) - P.tau pk Φ br b ∈ C.V
    unfold tau
    split_ifs
    · rw [sub_self, sub_zero]
      exact C.V.zero_mem
    · rw [sub_zero, sub_self]
      exact C.V.zero_mem
  | succ r ih =>
    intro hr b
    have h : r < n := by omega
    have IH := ih (by omega)
    set i : Fin n := ⟨r, h⟩ with hi
    set B := (wiring op).bad P.F Φ
    set o := P.logicalFaults pk mk Φ br
    by_cases hb : (op i).acts b = true
    · have hL : P.logL pk Φ br (r + 1) b = P.logical pk Φ br (Sum.inr ⟨(i, b), hb⟩) := by
        rw [logL, lastLink_succ_of_acts op b h hb]
      have hF : P.logFrame op B o (r + 1) b = P.opAct (op i) (P.logFrame op B o r) b +
          if (MBLoc.gate i : MBLoc m n) ∈ B then o.frame (Sum.inr ⟨(i, b), hb⟩) else 0 := by
        rw [logFrame, dite_eq_left h, dite_eq_left hb]
      have hD : P.opAct (op i) (P.logL pk Φ br r) b - P.opAct (op i) (P.logFrame op B o r) b -
          P.opAct (op i) (P.compAct op r (P.tau pk Φ br)) b ∈ C.V := by
        have := P.opAct_mem (op i) IH b
        rwa [show (fun b => P.logL pk Φ br r b - P.logFrame op B o r b -
            P.compAct op r (P.tau pk Φ br) b) = P.logL pk Φ br r - P.logFrame op B o r -
            P.compAct op r (P.tau pk Φ br) from rfl, map_sub, map_sub] at this
      rw [hL, hF, compAct_succ P op h]
      by_cases hg : (MBLoc.gate i : MBLoc m n) ∈ B
      · rw [ite_eq_left hg]
        change P.logical pk Φ br (Sum.inr ⟨(i, b), hb⟩) -
          (P.opAct (op i) (P.logFrame op B o r) b + (P.logical pk Φ br (Sum.inr ⟨(i, b), hb⟩) -
            P.opAct (op i) (P.logL pk Φ br r) b)) -
              P.opAct (op i) (P.compAct op r (P.tau pk Φ br)) b ∈ C.V
        have : P.logical pk Φ br (Sum.inr ⟨(i, b), hb⟩) -
            (P.opAct (op i) (P.logFrame op B o r) b + (P.logical pk Φ br (Sum.inr ⟨(i, b), hb⟩) -
              P.opAct (op i) (P.logL pk Φ br r) b)) -
                P.opAct (op i) (P.compAct op r (P.tau pk Φ br)) b =
            P.opAct (op i) (P.logL pk Φ br r) b - P.opAct (op i) (P.logFrame op B o r) b -
              P.opAct (op i) (P.compAct op r (P.tau pk Φ br)) b := by abel
        rw [this]
        exact hD
      · rw [ite_eq_right hg, add_zero]
        have hcorr := hok.gate i hg b hb
        have hcongr : P.opAct (op i) (fun b' => C.dec (br.st pk i.val b')) b =
            P.opAct (op i) (P.logL pk Φ br r) b := by
          refine P.opAct_congr (fun b' hb' => ?_) hb
          rw [logL, P.logical_of_notMem pk (by rw [cons_lastLink_gate op hb']; exact hg),
            ← br.st_eq]
        rw [hcongr] at hcorr
        have : P.logical pk Φ br (Sum.inr ⟨(i, b), hb⟩) - P.opAct (op i) (P.logFrame op B o r) b -
              P.opAct (op i) (P.compAct op r (P.tau pk Φ br)) b =
            (P.logical pk Φ br (Sum.inr ⟨(i, b), hb⟩) - P.opAct (op i) (P.logL pk Φ br r) b) +
              (P.opAct (op i) (P.logL pk Φ br r) b - P.opAct (op i) (P.logFrame op B o r) b -
                P.opAct (op i) (P.compAct op r (P.tau pk Φ br)) b) := by abel
        rw [this]
        exact C.V.add_mem hcorr hD
    · have hL : P.logL pk Φ br (r + 1) b = P.logL pk Φ br r b := by
        rw [logL, logL, lastLink_succ_of_not_acts op b h hb]
      have hF : P.logFrame op B o (r + 1) b = P.logFrame op B o r b := by
        rw [logFrame, dite_eq_left h, dite_eq_right hb]
      rw [hL, hF, compAct_succ P op h, P.opAct_of_not_acts hb]
      exact IH b

/-- **Lemma 14.5 with a spread budget**, for any branch whose good exRecs are correct. -/
theorem exists_logFlip_eqOf (hdet : P.IsDeterministic pk op mk)
    {Φ : Finset (Sites op Le Lp L₁ L₂ Lm)} {br : P.Branches op}
    (hok : P.GoodCorrect pk mk Φ br) :
    ∃ o : LogicalFaults C M op, P.logFlip op mk ((wiring op).bad P.F Φ) o = br.flip pk mk := by
  refine ⟨P.logicalFaults pk mk Φ br, funext fun b => ?_⟩
  unfold logFlip
  split_ifs with hm
  · rfl
  · have hinv := P.invariant hok n le_rfl b
    have hL : P.logL pk Φ br n b = C.dec (br.st pk n b) := by
      rw [logL, P.logical_of_notMem pk (by rw [cons_lastLink_meas op b]; exact hm), ← br.st_eq]
    rw [hok.meas b hm, ← hL]
    have hτ := hdet (P.tau pk Φ br) (P.tau_mem hok) b
    have h2 := P.measF_V (mk b) _ hinv
    rw [map_sub, map_sub, hτ, sub_zero, sub_eq_zero] at h2
    exact h2.symm

end Lemma145

/-! #### Theorem 14.1 inside `FT(C)` -/

section Count

variable {P op} {pk mk} {Φ : Finset (Sites op Le Lp L₁ L₂ Lm)} {br : P.Branches op}

theorem sum_optFaults_eq (s : Finset (Fin m)) (cut : Fin m → Bool) (θ : Fin m → P.BrE) :
    ∑ b ∈ s, P.optFaults (cut b) (θ b) =
      ∑ b ∈ s.filter (fun b => cut b = false), #(P.ecSupp (θ b)) := by
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  unfold optFaults
  cases cut b <;> simp

/-- **Theorem 14.1 inside `FT(C)` with a spread budget**: every exRec with at most `F` faults
(Procedure 14.1) is correct. -/
theorem goodCorrect_count (hb : br.Confined Φ) : P.GoodCorrect pk mk Φ br := by
  refine ⟨fun b h0 => ?_, fun i hg b hbact => ?_, fun b hm => ?_⟩
  · -- preparation exRecs
    set c := P.linkCut Φ (Sum.inl b : Link op) with hc
    have hcut : (wiring op).cutOf P.F Φ (MBLoc.prep b) (Sum.inl b) = c :=
      Wiring.cutBy_of_prod_eq _ rfl
    have hcard := (wiring op).card_faultsIn_le_of_notMem_bad h0
    have hsum := (wiring op).sum_card_le_card_faultsIn (Φ := Φ) (j := MBLoc.prep b)
      (cut := (wiring op).cutOf P.F Φ (MBLoc.prep b)) (if c = true then ∅ else {Sum.inl b})
      (fun k => P.ecSupp (br.ec k)) (P.prepSupp (br.prep b))
      (fun k hk => by
        by_cases hct : c = true
        · simp [hct] at hk
        · rw [ite_eq_right hct, mem_singleton] at hk
          subst hk
          exact Or.inr ⟨rfl, by rw [hcut]; simpa using hct⟩)
      (fun k _ a ha => hb.2.1 k a ha) (fun a ha => hb.1 b a ha)
    have hp : #(P.prepSupp (br.prep b)) = Finset.card (α := locTy op Lp Lm (fun _ : G₁ => L₁)
        (fun _ : G₂ => L₂) (MBLoc.prep b)) (P.prepSupp (br.prep b)) := rfl
    have hfaults : #(P.prepSupp (br.prep b)) + P.optFaults c (br.ec (Sum.inl b)) ≤ P.F := by
      unfold optFaults
      cases hct : c <;> simp [hct] at hsum ⊢ <;> omega
    exact P.prepCorrect (pk b) c (br.prep b) (br.ec (Sum.inl b)) hfaults
  · -- gate exRecs
    have hcard := (wiring op).card_faultsIn_le_of_notMem_bad hg
    set lead : Fin m → Link op := fun b' => lastLink op b' i.val with hlead
    set trail : Fin m → Link op := outLink op i with htrail
    set c : Fin m → Bool := fun b' => P.linkCut Φ (trail b') with hc
    have hleadc : ∀ b' ∈ (op i).blocks, (lead b').cons = MBLoc.gate i :=
      fun b' hb' => cons_lastLink_gate op (MBGate.mem_blocks.mp hb')
    have htrailp : ∀ b' ∈ (op i).blocks, (trail b').prod = MBLoc.gate i :=
      fun b' hb' => prod_outLink op (MBGate.mem_blocks.mp hb')
    have hdisj : Disjoint ((op i).blocks.image lead)
        (((op i).blocks.filter fun b' => c b' = false).image trail) := by
      refine disjoint_left.mpr fun k hk hk' => ?_
      obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp hk
      obtain ⟨b₂, hb₂, he⟩ := mem_image.mp hk'
      have h1 := (wiring op).rk_lt (lead b₁)
      have h2 : (lead b₁).prod = MBLoc.gate i := he ▸ htrailp b₂ (mem_filter.mp hb₂).1
      change MBLoc.rk (lead b₁).prod < MBLoc.rk (lead b₁).cons at h1
      rw [h2, hleadc b₁ hb₁] at h1
      exact lt_irrefl _ h1
    have hsum := (wiring op).sum_card_le_card_faultsIn (Φ := Φ) (j := MBLoc.gate i)
      (cut := (wiring op).cutOf P.F Φ (MBLoc.gate i))
      ((op i).blocks.image lead ∪ ((op i).blocks.filter fun b' => c b' = false).image trail)
      (fun k => P.ecSupp (br.ec k)) (P.opSupp (op i) (br.gate i))
      (fun k hk => by
        rcases mem_union.mp hk with hk | hk
        · obtain ⟨b', hb', rfl⟩ := mem_image.mp hk
          exact Or.inl (hleadc b' hb')
        · obtain ⟨b', hb', rfl⟩ := mem_image.mp hk
          refine Or.inr ⟨htrailp b' (mem_filter.mp hb').1, ?_⟩
          change (wiring op).cutBy (Wiring.countBad P.F) Φ (MBLoc.gate i) (trail b') = false
          rw [(wiring op).cutBy_of_prod_eq (k := trail b') (j := MBLoc.gate i)
            (htrailp b' (mem_filter.mp hb').1)]
          exact (mem_filter.mp hb').2)
      (fun k _ a ha => hb.2.1 k a ha) (fun a ha => hb.2.2.1 i a ha)
    rw [sum_union hdisj, sum_image (fun b₁ _ b₂ _ h => by
        simpa [hlead] using congrArg Link.blk h),
      sum_image (fun b₁ _ b₂ _ h => by simpa [htrail] using congrArg Link.blk h)] at hsum
    have h2 : ∑ b' ∈ (op i).blocks, P.optFaults (c b') (br.ec (trail b')) =
        ∑ b' ∈ (op i).blocks.filter (fun b' => c b' = false), #(P.ecSupp (br.ec (trail b'))) :=
      sum_optFaults_eq _ _ _
    have hop : #(P.opSupp (op i) (br.gate i)) = Finset.card (α := locTy op Lp Lm
        (fun _ : G₁ => L₁) (fun _ : G₂ => L₂) (MBLoc.gate i)) (P.opSupp (op i) (br.gate i)) := rfl
    have hgood : ∑ b' ∈ (op i).blocks, #(P.ecSupp (br.ec (lead b'))) +
        #(P.opSupp (op i) (br.gate i)) +
        ∑ b' ∈ (op i).blocks, P.optFaults (c b') (br.ec (trail b')) ≤ P.F := by
      omega
    have hcorr := P.opCorrect_of_good (op i) (br.gate i) (fun b' => br.inFrame pk (lead b'))
      (fun b' => br.ec (lead b')) (fun b' => br.ec (trail b')) c hgood hbact
    have hst : ∀ b', P.ecOut (br.inFrame pk (lead b')) (br.ec (lead b')) = br.st pk i.val b' :=
      fun b' => (br.st_eq pk b' i.val).symm
    simp only [hst] at hcorr
    have ht : trail b = Sum.inr ⟨(i, b), hbact⟩ := outLink_eq op hbact
    have hl : P.logical pk Φ br (Sum.inr ⟨(i, b), hbact⟩) =
        C.dec (P.optOut (c b) (P.opOut (op i) (br.gate i) (br.st pk i.val) b)
          (br.ec (trail b))) := by
      rw [hc]
      dsimp only
      rw [ht]
      rfl
    rw [hl]
    exact hcorr
  · -- measurement exRecs
    have hcard := (wiring op).card_faultsIn_le_of_notMem_bad hm
    have hsum := (wiring op).sum_card_le_card_faultsIn (Φ := Φ) (j := MBLoc.meas b)
      (cut := (wiring op).cutOf P.F Φ (MBLoc.meas b)) {lastLink op b n}
      (fun k => P.ecSupp (br.ec k)) (P.measSupp (br.meas b))
      (fun k hk => by
        rw [mem_singleton] at hk
        subst hk
        exact Or.inl (cons_lastLink_meas op b))
      (fun k _ a ha => hb.2.1 k a ha) (fun a ha => hb.2.2.2 b a ha)
    rw [sum_singleton] at hsum
    have hm' : #(P.measSupp (br.meas b)) = Finset.card (α := locTy op Lp Lm (fun _ : G₁ => L₁)
        (fun _ : G₂ => L₂) (MBLoc.meas b)) (P.measSupp (br.meas b)) := rfl
    rw [Branches.flip, br.st_eq]
    exact P.measCorrect (mk b) _ _ _ (by omega)

/-- **Lemma 14.5 with a spread budget** (Gottesman, p. 266, with Aharonov and Ben-Or's sparse
fault sets): for every fault path `Φ` of `FT(C)` and every branch confined to `Φ`, the noisy
logical circuit `C` in which the locations whose exRecs have more than `F` faults (Procedure
14.1) are noisy, and all others ideal, has the same outcome flips. -/
theorem exists_logFlip_eq (hdet : P.IsDeterministic pk op mk) (hb : br.Confined Φ) :
    ∃ o : LogicalFaults C M op, P.logFlip op mk ((wiring op).bad P.F Φ) o = br.flip pk mk :=
  P.exists_logFlip_eqOf hdet (goodCorrect_count hb)

/-- **Theorem 14.2 with a spread budget**: if every exRec has at most `F` faults, the outcomes
are the ideal ones. -/
theorem flip_eq_zero_of_good (hdet : P.IsDeterministic pk op mk) (hb : br.Confined Φ)
    (hgood : ∀ j, ((wiring op).faultsIn Φ j fun _ => false).card ≤ P.F) : br.flip pk mk = 0 := by
  obtain ⟨o, ho⟩ := exists_logFlip_eq hdet hb
  rw [← ho, (wiring op).bad_eq_empty_of_faultsIn hgood, logFlip_empty]

end Count

/-! #### Level reduction -/

section LevelReduction

variable [Fintype M] [DecidableEq M]

/-- **The noisy fault-tolerant simulation `FT(C)`** as a `NoisyCircuit`: a realization confined to
`Φ` is a branch confined to `Φ`, and its outcome is the tuple of the outcome flips. -/
noncomputable def ftCircuit (hdet : P.IsDeterministic pk op mk) :
    NoisyCircuit (Sites op Le Lp L₁ L₂ Lm) (Fin m → M) where
  Real Φ := {br : P.Branches op // br.Confined Φ}
  out br := pointDistOn (br.val.flip pk mk)
  ideal := pointDistOn 0
  isProbDist_out _ := isProbDist_pointDistOn _
  isProbDist_ideal := isProbDist_pointDistOn _
  out_empty br := by
    change pointDistOn (br.val.flip pk mk) = pointDistOn 0
    rw [flip_eq_zero_of_good hdet br.property fun j => by simp [Wiring.faultsIn]]

/-- **The noisy logical circuit `C`**: a realization confined to `B` is a choice of logical
faults at the locations of `B`. -/
def logCircuit : NoisyCircuit (MBLoc m n) (Fin m → M) where
  Real _ := LogicalFaults C M op
  out {B} o := pointDistOn (P.logFlip op mk B o)
  ideal := pointDistOn 0
  isProbDist_out _ := isProbDist_pointDistOn _
  isProbDist_ideal := isProbDist_pointDistOn _
  out_empty o := by
    change pointDistOn (P.logFlip op mk ∅ o) = pointDistOn 0
    rw [logFlip_empty]

variable [Fintype Le] [Fintype Lp] [Fintype L₁] [Fintype L₂] [Fintype Lm]

/-- **Level reduction with a spread budget**: `FT(C)` and `C` form a `LevelReduction` whose
malignant sets for the location `j` are all sets of `F + 1` locations of the exRec of `j`. -/
noncomputable def levelReduction (hdet : P.IsDeterministic pk op mk) :
    LevelReduction (P.ftCircuit pk op mk hdet) (P.logCircuit op mk) where
  bad := (wiring op).bad P.F
  malignant j := ((wiring op).exRec j fun _ => false).powersetCard (P.F + 1)
  sim r := by
    obtain ⟨o, ho⟩ := exists_logFlip_eq hdet r.property
    exact ⟨o, by change pointDistOn _ = pointDistOn _; rw [ho]⟩
  exists_disjoint_witness Φ := (wiring op).exists_disjoint_witness_full Φ

variable (Le Lp L₁ L₂ Lm) in
/-- The exRecs have at most `A` locations: a preparation exRec (preparation and trailing EC), a
one-block gate exRec (two ECs and the gadget), a two-block gate exRec (four ECs and the gadget)
and a measurement exRec (leading EC and measurement). -/
def ExRecSizeLE (A : ℕ) : Prop :=
  Fintype.card Le + Fintype.card Lp ≤ A ∧ 2 * Fintype.card Le + Fintype.card L₁ ≤ A ∧
    4 * Fintype.card Le + Fintype.card L₂ ≤ A ∧ Fintype.card Le + Fintype.card Lm ≤ A

theorem ExRecSizeLE.toMB {A : ℕ} (h : ExRecSizeLE Le Lp L₁ L₂ Lm A) :
    PauliFrame.MBProtocol.ExRecSizeLE (G₁ := G₁) (G₂ := G₂) Le Lp Lm (fun _ => L₁) (fun _ => L₂)
      A :=
  ⟨h.1, fun _ => h.2.1, fun _ => h.2.2.1, h.2.2.2⟩

/-- **The size of the exRecs of `FT(C)`**. -/
theorem card_exRec_le {A : ℕ} (hA : ExRecSizeLE Le Lp L₁ L₂ Lm A) (j : MBLoc m n)
    (cut : Link op → Bool) :
    ((wiring op).exRec (Le := Le) (Lg := locTy op Lp Lm (fun _ : G₁ => L₁) (fun _ : G₂ => L₂))
      j cut).card ≤ A :=
  PauliFrame.MBProtocol.card_exRec_le op hA.toMB j cut

variable [DecidableEq Le] [DecidableEq Lp] [DecidableEq L₁] [DecidableEq L₂] [DecidableEq Lm]

/-- **Level reduction with uniform rates and a spread budget**: noise of rate at most `q` on
`FT(C)` is simulated by noise of rate at most `A.choose (F + 1) * q ^ (F + 1)` on `C`. -/
theorem levelReduces (hdet : P.IsDeterministic pk op mk) (I : Type*) [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp L₁ L₂ Lm A) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (P.ftCircuit pk op mk hdet) (P.logCircuit op mk) q
      (A.choose (P.F + 1) * q ^ (P.F + 1)) :=
  (P.levelReduction pk op mk hdet).levelReduces_choose
    (fun j => (wiring op).exRec j fun _ => false) (fun _ => subset_rfl)
    (fun j => card_exRec_le op hA j _) hq

/-- **One level of fault tolerance with a spread budget**: under noise of rate at most `q` on
`FT(C)`, the outcome flips are `0` except with probability at most
`(2 m + n) * A.choose (F + 1) * q ^ (F + 1)`. -/
theorem statDist_out_le (hdet : P.IsDeterministic pk op mk) {I : Type*} [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp L₁ L₂ Lm A) {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise (P.ftCircuit pk op mk hdet) I) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out (pointDistOn 0) ≤ (2 * m + n) * (A.choose (P.F + 1) * q ^ (P.F +
        1)) := by
  obtain ⟨ν', hout, hrate⟩ := P.levelReduces pk op mk hdet I hA hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  rw [MBLoc.card_eq] at h
  exact_mod_cast h

end LevelReduction

end Protocol

end ABOSpread
