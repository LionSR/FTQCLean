/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ChannelView

/-!
# Locations ideal up to coherent sums over their labels (Section 15.3.1)

Gottesman, Section 15.3.1, p. 287: phase errors on classical data do not matter, so a classical
code suffices for the classical part of a measurement-free protocol. A repetition code does not
correct phase errors: one fault in a gadget acting on an encoded bit leaves an operator diagonal
in the encoded bit, correlated with the environment. A location simulated by a good rectangle
is therefore not an ideal location in the sense of `HilbertStrip.KFam.IdealOn`.

Here the ideal channel of a location acting on classical data carries a label for every value of
the data it reads (its Kraus operators are `U P_s`, `P_s` the projector on the value `s`), and a
location of a realization is **coherently ideal** when each of its Kraus operators is a sum over
the labels `∑ₐ G a ⊗ A a` of the ideal Kraus operators times operators on the environment. For a
unitary gate this is `gate ⊗ A`; for a gate reading bits it allows every operator diagonal in
these bits (with the environment) before the gate, and never dephases anything.

The realizations with such locations, `ChCircuit.CohRealization`, are the realizations
`CMCircuit.ViewRealization` of the circuit `ChCircuit.toCM` in which every location may be faulty
and the locations outside the fault path satisfy the condition `CMCircuit.cohCond`; the
block-local ones satisfy `CMCircuit.blockCond` too.

Such realizations have the ideal outcome distribution when the circuit keeps a *classical
record*: a configuration `cfg x` of every basis state (the values of its bits) which the Kraus
operators of the locations transform injectively, and which distinguishes the outputs of two
labels of a location with orthogonal ranges (`ChCircuit.IsClassical`).

## Main definitions

* `KFam.CohIdealOn G K`, `KFam.SpanLE G G'`.
* `CMCircuit.cohCond`: the coherently ideal location of the selected instrument.
* `ChCircuit.CohRealization`, `ChCircuit.CohLocalRealization`, `ChCircuit.AnyCohRealization`.
* `ChCircuit.IsClassical C cfg inv`.

## Main statements

* `KFam.IdealOn.cohIdealOn`, `KFam.CohIdealOn.of_spanLE`, `KFam.cohIdealOn_extOne_of_spanLE`.
* `KFam.CohIdealOn.gram` (the environment operators of the labels: normalized, and orthogonal
  for two labels whose Kraus operators do not have orthogonal ranges).
* `CMCircuit.cohCond_of_idealCond`: an ideal location is coherently ideal.
* `ChCircuit.CohRealization.out_eq_readout`: the outcome distribution is the readout of the maps
  at the locations.
* `KFam.CohIdealOn.idealOn_unitFam`: for a unitary gate the two notions agree.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.2, 10.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace KFam

variable {L R : Type}

/-- **A coherently ideal location of the channel `G` with an environment `R`**: every Kraus
operator of `K` is a sum over the labels of `G` of the Kraus operator of the label times an
operator on the environment. -/
def CohIdealOn (G : KFam L) (K : KFam (L × R)) : Prop :=
  ∀ k, ∃ A : G.idx → Matrix R R ℂ, K.op k = ∑ a, G.op a ⊗ₖ A a

/-- Every Kraus operator of `G` is a combination of Kraus operators of `G'`: `G'` has the finer
labels. -/
def SpanLE (G G' : KFam L) : Prop :=
  ∀ k, G.op k ∈ Submodule.span ℂ (Set.range G'.op)

theorem SpanLE.refl (G : KFam L) : SpanLE G G :=
  fun k => Submodule.subset_span ⟨k, rfl⟩

theorem SpanLE.trans {G G' G'' : KFam L} (h : SpanLE G G') (h' : SpanLE G' G'') :
    SpanLE G G'' := fun k =>
  Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact h' a) (h k)

/-- **An ideal location is coherently ideal.** -/
theorem IdealOn.cohIdealOn [Fintype R] [DecidableEq R] {G : KFam L} {K : KFam (L × R)}
    (h : IdealOn G K) : CohIdealOn G K := by
  classical
  obtain ⟨lab, A, hK, -⟩ := h
  intro k
  refine ⟨fun a => if a = lab k then A k else 0, ?_⟩
  rw [Finset.sum_eq_single (lab k) (fun b _ hb => by simp only [hb, ↓reduceIte, kronecker_zero])
    (fun h => absurd (mem_univ _) h)]
  simp only [↓reduceIte, hK k]

/-- The coefficients of a Kraus operator of `G` in the Kraus operators of a channel `G'` with
finer labels. -/
theorem SpanLE.exists_coeff {G G' : KFam L} (hG : SpanLE G G') (a : G.idx) :
    ∃ c : G'.idx → ℂ, G.op a = ∑ b, c b • G'.op b := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hG a)
  exact ⟨c, hc.symm⟩

/-- **A coherently ideal location stays coherently ideal for finer labels.** -/
theorem CohIdealOn.of_spanLE {G G' : KFam L} {K : KFam (L × R)} (h : CohIdealOn G K)
    (hG : SpanLE G G') : CohIdealOn G' K := by
  choose c hc using hG.exists_coeff
  intro k
  obtain ⟨A, hA⟩ := h k
  refine ⟨fun b => ∑ a, c a b • A a, ?_⟩
  simp only [hA, hc, sum_kronecker_left, smul_kronecker, HilbertExRec.kronecker_sum,
    kronecker_smul]
  exact Finset.sum_comm

/-- **The channel `G` with the identity on the environment is a coherently ideal location of a
channel with finer labels.** -/
theorem cohIdealOn_extOne_of_spanLE [DecidableEq R] {G G' : KFam L} (hG : SpanLE G G') :
    CohIdealOn G' (extOne (R := R) G) := by
  intro k
  obtain ⟨c, hc⟩ := hG.exists_coeff k
  refine ⟨fun b => c b • (1 : Matrix R R ℂ), ?_⟩
  change G.op k ⊗ₖ (1 : Matrix R R ℂ) = _
  simp only [hc, sum_kronecker_left, smul_kronecker, kronecker_smul]

section Proj

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A Kraus operator of a projective instrument is fixed by its initial projection:
`G a (G a† G a) = G a`. -/
theorem IsProj.mul_proj_self {G : KFam X} (h : G.IsProj) (a : G.idx) :
    G.op a * ((G.op a)ᴴ * G.op a) = G.op a := by
  set P := (G.op a)ᴴ * G.op a with hPdef
  have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.idem a, sub_self]
  have h0 : (G.op a * (1 - P))ᴴ * (G.op a * (1 - P)) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (G.op a)ᴴ, ← hPdef, hP1,
      Matrix.mul_zero]
  have h1 := conjTranspose_mul_self_eq_zero.1 h0
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

/-- The initial projection of a Kraus operator of a projective instrument annihilates the other
Kraus operators: `G a (G b† G b) = 0` for `a ≠ b`. -/
theorem IsProj.mul_proj_ne {G : KFam X} (h : G.IsProj) {a b : G.idx} (hab : a ≠ b) :
    G.op a * ((G.op b)ᴴ * G.op b) = 0 := by
  have h0 : (G.op a * ((G.op b)ᴴ * G.op b))ᴴ * (G.op a * ((G.op b)ᴴ * G.op b)) = 0 := by
    rw [conjTranspose_mul, (isHermitian_conjTranspose_mul_self _).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (G.op a)ᴴ, h.orth a b hab, Matrix.mul_zero]
  exact conjTranspose_mul_self_eq_zero.1 h0

end Proj

/-- `Q ⊗ S = 0` forces `S = 0` when `Q ≠ 0`. -/
theorem eq_zero_of_kronecker_eq_zero {R₁ : Type} {Q : Matrix L L ℂ} (hQ : Q ≠ 0)
    {S : Matrix R₁ R₁ ℂ} (h : Q ⊗ₖ S = 0) : S = 0 :=
  eq_of_kronecker_eq_left hQ (h.trans (kronecker_zero Q).symm)

/-- **The environment operators of a coherently ideal trace-preserving location of a projective
instrument**: for every label they form a trace-preserving family, and for two labels whose
Kraus operators do not have orthogonal ranges they are orthogonal. -/
theorem CohIdealOn.gram [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] {G : KFam L}
    {K : KFam (L × R)} (hG : G.IsProj) (hK : K.IsTP) (A : K.idx → G.idx → Matrix R R ℂ)
    (hA : ∀ k, K.op k = ∑ a, G.op a ⊗ₖ A k a) :
    (∀ a, ∑ k, (A k a)ᴴ * A k a = 1) ∧
      ∀ a b, a ≠ b → (G.op a)ᴴ * G.op b ≠ 0 → ∑ k, (A k a)ᴴ * A k b = 0 := by
  have hKP : ∀ k c, K.op k * (((G.op c)ᴴ * G.op c) ⊗ₖ (1 : Matrix R R ℂ)) =
      G.op c ⊗ₖ A k c := by
    intro k c
    rw [hA k, Finset.sum_mul, Finset.sum_eq_single c (fun b _ hb => by
        rw [← mul_kronecker_mul, hG.mul_proj_ne hb, zero_kronecker])
      (fun h => absurd (mem_univ _) h), ← mul_kronecker_mul, hG.mul_proj_self, Matrix.mul_one]
  have key : ∀ c d, ((G.op c)ᴴ * G.op d) ⊗ₖ ∑ k, (A k c)ᴴ * A k d =
      ((G.op c)ᴴ * G.op c * ((G.op d)ᴴ * G.op d)) ⊗ₖ (1 : Matrix R R ℂ) := by
    intro c d
    calc ((G.op c)ᴴ * G.op d) ⊗ₖ ∑ k, (A k c)ᴴ * A k d
        = ∑ k, (K.op k * (((G.op c)ᴴ * G.op c) ⊗ₖ (1 : Matrix R R ℂ)))ᴴ *
            (K.op k * (((G.op d)ᴴ * G.op d) ⊗ₖ (1 : Matrix R R ℂ))) := by
          simp only [hKP, conjTranspose_kronecker, ← mul_kronecker_mul,
            HilbertExRec.kronecker_sum]
      _ = (((G.op c)ᴴ * G.op c) ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (∑ k, (K.op k)ᴴ * K.op k) *
            (((G.op d)ᴴ * G.op d) ⊗ₖ (1 : Matrix R R ℂ)) := by
          simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [hK, Matrix.mul_one, conjTranspose_kronecker,
            (isHermitian_conjTranspose_mul_self _).eq, conjTranspose_one, ← mul_kronecker_mul,
            Matrix.mul_one]
  refine ⟨fun a => ?_, fun a b hab hne => ?_⟩
  · have h1 := key a a
    rw [hG.idem a] at h1
    exact eq_of_kronecker_eq_left (hG.conjTranspose_mul_ne a) h1
  · have h1 := key a b
    rw [hG.orth a b hab, zero_kronecker] at h1
    exact eq_zero_of_kronecker_eq_zero hne h1

/-- **For a unitary gate, coherently ideal trace-preserving locations are ideal locations.** -/
theorem CohIdealOn.idealOn_unitFam [Fintype L] [DecidableEq L] [Nonempty L] [Fintype R]
    [DecidableEq R] {U : Matrix L L ℂ} (hU : Uᴴ * U = 1) {K : KFam (L × R)} (hK : K.IsTP)
    (h : CohIdealOn (unitFam U) K) : IdealOn (unitFam U) K := by
  choose A hA using h
  have h1 := (CohIdealOn.gram (isProj_unitFam hU) hK A hA).1 ()
  refine ⟨fun _ => (), fun k => A k (), fun k => ?_, fun a => ?_⟩
  · rw [hA k]
    exact Fintype.sum_unique (fun a : Unit => U ⊗ₖ A k a)
  · rw [Finset.sum_filter]
    exact (Finset.sum_congr rfl fun _ _ => ite_eq_left rfl).trans h1

end KFam

/-- **The coherently ideal location**: every Kraus operator is a sum over the labels of the
selected instrument of the Kraus operator of the label times an operator on the environment. -/
def CMCircuit.cohCond {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L]
    (C : CMCircuit n L M Out) (R : Type) : C.LocCond R :=
  fun j m K _ => KFam.CohIdealOn (C.gateK j m) K

/-- **An ideal location is coherently ideal.** -/
theorem CMCircuit.cohCond_of_idealCond {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L]
    {C : CMCircuit n L M Out} {R : Type} [Fintype R] [DecidableEq R] {j : Fin (n + 2)} {m : M}
    {K : KFam (L × R)} {cl : K.idx → C.O j} (h : C.idealCond R j m K cl) :
    C.cohCond R j m K cl :=
  (IdealCM.idealOn h).cohIdealOn

namespace ChCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : ChCircuit n L Out)

/-- **A realization of the channel circuit `C` whose locations outside the fault path `F` are
coherently ideal**, with the environment `R`: a realization of the circuit with a one-valued memory
in the class of `CMCircuit.cohCond`. -/
abbrev CohRealization (R : Type) [Fintype R] [DecidableEq R] (F : Finset (Fin (n + 2))) : Type 1 :=
  {r : C.toCM.ViewRealization R univ // r.Meets F (C.toCM.cohCond R) (C.toCM.anyCond R)}

namespace CohRealization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **Maps at every location, coherently ideal outside `F`, as a realization of the class.** -/
noncomputable def ofShadow (s : C.shadow.Realization R univ)
    (h : ∀ j ∉ F, KFam.CohIdealOn (C.gate j) (s.loc j)) : C.CohRealization R F :=
  ⟨C.viewOfShadow s fun j _ => (C.nonempty_idx j).some, fun j hj _ => h j hj,
    fun _ _ => trivial⟩

variable (r : C.CohRealization R F)

/-- The maps at the locations, as a realization of the shadow circuit with every location
faulty. -/
noncomputable def toShadow : C.shadow.Realization R univ :=
  C.shadowOfView r.val

theorem toShadow_ofShadow (s : C.shadow.Realization R univ)
    (h : ∀ j ∉ F, KFam.CohIdealOn (C.gate j) (s.loc j)) : (ofShadow s h).toShadow = s :=
  rfl

/-- The map applied at each location. -/
noncomputable abbrev loc (j : Fin (n + 2)) : KFam (L × R) :=
  r.toShadow.loc j

theorem loc_tp (j : Fin (n + 2)) : (r.loc j).IsTP :=
  r.toShadow.loc_tp j

/-- Locations outside the fault path are coherently ideal locations of their channels. -/
theorem loc_ideal (j : Fin (n + 2)) (hj : j ∉ F) : KFam.CohIdealOn (C.gate j) (r.loc j) :=
  r.property.1 j hj ()

/-- The state after the first `m` locations. -/
noncomputable def state (m : ℕ) : Matrix (L × R) (L × R) ℂ :=
  r.toShadow.state m

/-- **The outcome distribution of the realization.** -/
noncomputable def out [DecidableEq Out] : Out → ℝ :=
  r.val.out

/-- **The outcome distribution is the readout of the state after the last location.** -/
theorem out_eq_readout [DecidableEq Out] :
    r.out = C.shadow.readout (r.state (n + 2)) :=
  C.out_eq_readout r.val

theorem isProbDist_out [Fintype Out] [DecidableEq Out] : IsProbDist r.out :=
  r.val.isProbDist_out

end CohRealization

/-- **A classical record of the circuit `C`**: a configuration `cfg x` of every basis state and
sets `inv m` of configurations containing those that occur before the location `m`, such that

* the Kraus operators of the ideal channels are injective on configurations: two transitions
  `x → y`, `x' → y'` of one Kraus operator with `cfg y = cfg y'` have `cfg x = cfg x'`;
* two different labels of a location whose Kraus operators have orthogonal ranges lead from
  configurations of `inv` to different configurations.

For a circuit acting on bits by classical gates, `cfg` is the value of the bits. -/
structure IsClassical {S : Type} (cfg : L → S) (inv : ℕ → S → Prop) : Prop where
  inv_input : ∀ x, C.input x ≠ 0 → inv 0 (cfg x)
  inv_step : ∀ (j : Fin (n + 2)) (a : (C.gate j).idx) (x y : L), inv j (cfg x) →
    (C.gate j).op a y x ≠ 0 → inv (j + 1) (cfg y)
  inj : ∀ (j : Fin (n + 2)) (a : (C.gate j).idx) (x y x' y' : L), (C.gate j).op a y x ≠ 0 →
    (C.gate j).op a y' x' ≠ 0 → cfg y = cfg y' → cfg x = cfg x'
  sep : ∀ (j : Fin (n + 2)) (a b : (C.gate j).idx), a ≠ b →
    ((C.gate j).op a)ᴴ * (C.gate j).op b = 0 → ∀ x y x' y' : L, inv j (cfg x) →
    inv j (cfg x') → (C.gate j).op a y x ≠ 0 → (C.gate j).op b y' x' ≠ 0 → cfg y ≠ cfg y'

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : ChCircuit n (B → Lb) Out) (blk : Fin (n + 2) → Finset B)

/-- **A realization of `C` with block-local faults and coherently ideal locations**: every
location, faulty or not, acts only on its blocks and their environments. -/
abbrev CohLocalRealization (Eb : Type) [Fintype Eb] [DecidableEq Eb] (F : Finset (Fin (n + 2))) :
    Type 1 :=
  {r : C.toCM.ViewRealization (B → Eb) univ //
    r.Meets F (C.toCM.cohCond (B → Eb)) (C.toCM.blockCond blk Eb)}

/-- **A realization of `C` with block-local faults, coherently ideal locations and an
environment of any type.** -/
abbrev AnyCohRealization (F : Finset (Fin (n + 2))) : Type 1 :=
  (i : CMCircuit.FinEnv) × C.CohLocalRealization blk i.1 F

variable {C blk} {F : Finset (Fin (n + 2))}

namespace CohLocalRealization

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **Block-local maps at every location, coherently ideal outside `F`, as a realization of the
class.** -/
noncomputable def ofShadow (s : C.shadow.Realization (B → Eb) univ)
    (h : ∀ j ∉ F, KFam.CohIdealOn (C.gate j) (s.loc j))
    (hloc : ∀ j k, HilbertMB.IsBlockLocal ((s.loc j).op k) (blk j)) :
    C.CohLocalRealization blk Eb F :=
  ⟨(CohRealization.ofShadow s h).val, fun j hj _ => h j hj, fun j _ k => hloc j k⟩

variable (r : C.CohLocalRealization blk Eb F)

/-- A block-local realization with coherently ideal locations is one with coherently ideal
locations. -/
def toCohRealization : C.CohRealization (B → Eb) F :=
  ⟨r.val, r.property.1, fun _ _ => trivial⟩

/-- The initial state of the environment. -/
noncomputable abbrev env : Matrix (B → Eb) (B → Eb) ℂ :=
  r.toCohRealization.toShadow.env

theorem env_psd : r.env.PosSemidef :=
  r.toCohRealization.toShadow.env_psd

theorem env_trace : r.env.trace = 1 :=
  r.toCohRealization.toShadow.env_trace

/-- The map applied at each location. -/
noncomputable def loc (j : Fin (n + 2)) : KFam ((B → Lb) × (B → Eb)) :=
  r.toCohRealization.loc j

/-- Locations outside the fault path are coherently ideal locations of their channels. -/
theorem loc_ideal (j : Fin (n + 2)) (hj : j ∉ F) : KFam.CohIdealOn (C.gate j) (r.loc j) :=
  r.toCohRealization.loc_ideal j hj

/-- Every location acts on its blocks and their environments only. -/
theorem loc_local (j : Fin (n + 2)) (k : (r.loc j).idx) :
    HilbertMB.IsBlockLocal ((r.loc j).op k) (blk j) :=
  r.property.2 j () k

end CohLocalRealization

namespace AnyCohRealization

/-- The environment of a block. -/
abbrev Eb (r : C.AnyCohRealization blk F) : Type :=
  r.1.1

/-- The realization. -/
abbrev real (r : C.AnyCohRealization blk F) : C.CohLocalRealization blk r.Eb F :=
  r.2

end AnyCohRealization

end Local

end ChCircuit

end HilbertStrip
