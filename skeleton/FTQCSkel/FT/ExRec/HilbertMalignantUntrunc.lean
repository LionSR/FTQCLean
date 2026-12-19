/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMalignantF

/-!
# The book's family of minimal malignant sets in Hilbert space

Gottesman's bound (14.42) sums over the minimal malignant sets of the exRec of a location, the
*untruncated* one. Procedure 14.1 truncates exRecs, and the proof of Theorem 14.6 passes from a
set malignant for a truncated exRec to the untruncated exRec by eq. (14.15): a fault-free EC
gadget followed by the ideal decoder is the ideal decoder. `FTQCLean.FT.ExRec.MalignantRefined`
shows that eq. (14.15) does not follow from the ECRP and the ECCP, and proves the book's form in
the Pauli-frame model under eq. (14.15) as a hypothesis. This file does the same in Hilbert space,
for arbitrary completely positive faults.

* `MBSim.HasIdealFaultFreeEC` (**eq. (14.15) in Hilbert space**): every link has an admissible
  fault-free EC map whose Kraus operators, followed by the \*-decoder, are the \*-decoder followed
  by operators on the syndrome register.
* `MBSim.MalignantF.untruncate`, `MBSim.Malignant.untruncate`: under eq. (14.15), a set malignant
  for a truncated exRec is malignant for the untruncated exRec.
* `MBSim.minMalF_eq_bookMinMalF`, `MBSim.minMal_eq_bookMinMal`: the family of minimal malignant
  sets used by the level reduction is the book's.
* `MBSim.exists_reduced_noise_bookMinMalF` (**Theorem 14.6 with the family of eq. (14.42) as
  printed, under eq. (14.15)**).
* `BareMB.bareSim_hasIdealFaultFreeEC`: the bare simulation satisfies eq. (14.15).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), eq. (14.15), Definition 14.7, Procedure 14.1, Theorem 14.6 (eq. (14.42)) and its
proof (eqs. (14.43)–(14.48)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MBSim

open HilbertStrip

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  (P : MBSim C Λ Xb R Le Lg)

/-- **Eq. (14.15) in Hilbert space**: the EC gadget of every link has an admissible fault-free
map each of whose Kraus operators `K` satisfies `D K = (1 ⊗ E) D` for the \*-decoder `D` and an
operator `E` on the syndrome register and the environments. A fault-free EC gadget followed by
the decoder is the decoder, on every input. -/
def HasIdealFaultFreeEC : Prop :=
  ∀ k : Lk, ∃ (K : KFam (∀ b, Xb b)) (E : K.idx → Matrix R R ℂ), P.admEC k ∅ K ∧
    ∀ a, P.dec * K.op a = ((1 : Matrix L L ℂ) ⊗ₖ E a) * P.dec

variable {P}

namespace Realization

variable {Φ Φ' : Finset (Site n Lk Le Lg)}

/-- **`r'` is `r` with ideal trailing EC gadgets on the cut output links of `j`**: the two
realizations have the same gadget of `j` and the same EC gadgets except on the output links of
`j` that are cut, where the EC maps of `r'` commute with the \*-decoder up to operators on the
syndrome register. -/
def IsFreeTrail (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) : Prop :=
  r'.gad j = r.gad j ∧ (∀ k, ¬ (Λ.W.prod k = j ∧ cut k = true) → r'.ec k = r.ec k) ∧
    ∀ k, Λ.W.prod k = j → cut k = true → ∃ E : (r'.ec k).idx → Matrix R R ℂ,
      ∀ a, P.dec * (r'.ec k).op a = ((1 : Matrix L L ℂ) ⊗ₖ E a) * P.dec

-- SKEL unit=g14.hm_untrunc size=M route=Φ' := Φ without the EC sites of the cut output links
omit [Fintype Lk] in
/-- **Completing a truncated exRec by fault-free trailing EC gadgets**: under eq. (14.15), every
realization `r` has a companion `r'` with ideal fault-free EC gadgets on the cut output links of
`j`, whose faults in the untruncated exRec of `j` are the faults of `r` in the truncated one. -/
theorem exists_freeTrail (h : P.HasIdealFaultFreeEC) (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) :
    ∃ (Φ' : Finset (Site n Lk Le Lg)) (r' : P.Realization Φ'),
      Λ.W.faultsIn Φ' j (fun _ => false) = Λ.W.faultsIn Φ j cut ∧ r'.IsFreeTrail r j cut := by
  sorry

-- SKEL unit=g14.hm_untrunc size=L route=factor the full rectangle through the cut ECs; sum E†E
/-- **A correct untruncated rectangle with ideal trailing EC gadgets is correct truncated.** If
every Kraus operator of the untruncated rectangle of `r'`, in decoded coordinates and on the
inputs filtered by `M₀`, acts as `G` on the logical register, so does every Kraus operator of the
rectangle of `r` truncated by `cut`. -/
theorem IsFreeTrail.decoded_rect {r' : P.Realization Φ'} {r : P.Realization Φ}
    {j : Fin (n + 2)} {cut : Lk → Bool} (hft : r'.IsFreeTrail r j cut)
    (M₀ : Matrix (L × R) (L × R) ℂ) (G : Matrix L L ℂ)
    (h : ∀ a', ∃ A' : Matrix R R ℂ,
      P.dec * (r'.rectK j fun _ => false).op a' * P.decᴴ * M₀ = G ⊗ₖ A') :
    ∀ a, ∃ A : Matrix R R ℂ, P.dec * (r.rectK j cut).op a * P.decᴴ * M₀ = G ⊗ₖ A := by
  sorry

-- SKEL unit=g14.hm_untrunc size=S route=same filters; rect from IsFreeTrail.decoded_rect
/-- Under the relation `IsFreeTrail`, correctness of the untruncated exRec of `r'` gives
correctness of the truncated exRec of `r` (per-block preparation). -/
theorem IsFreeTrail.correctAtF {r' : P.Realization Φ'} {r : P.Realization Φ}
    {j : Fin (n + 2)} {cut : Lk → Bool} (hft : r'.IsFreeTrail r j cut)
    (h : r'.CorrectAtF j fun _ => false) : r.CorrectAtF j cut := by
  sorry

-- SKEL unit=g14.hm_untrunc size=S route=same filters; CorrectOn from IsFreeTrail.decoded_rect
/-- Under the relation `IsFreeTrail`, correctness of the untruncated exRec of `r'` gives
correctness of the truncated exRec of `r` (blocks prepared at the first location). -/
theorem IsFreeTrail.correctAt {r' : P.Realization Φ'} {r : P.Realization Φ}
    {j : Fin (n + 2)} {cut : Lk → Bool} (hft : r'.IsFreeTrail r j cut)
    (h : r'.CorrectAt j fun _ => false) : r.CorrectAt j cut := by
  sorry

end Realization

/-! ### Truncated malignant sets are malignant for the untruncated exRec -/

/-- **Under eq. (14.15), a set malignant for a truncated exRec is malignant for the untruncated
exRec** (the step of the proof of Theorem 14.6 that lets eq. (14.42) sum over the malignant sets
of the exRec), per-block preparation. -/
theorem MalignantF.untruncate (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (hS : P.MalignantF j cut S) :
    P.MalignantF j (fun _ => false) S := by
  obtain ⟨Φ, r, rfl, hc⟩ := hS
  obtain ⟨Φ', r', hΦ', hft⟩ := r.exists_freeTrail h j cut
  exact ⟨Φ', r', hΦ', fun hc' => hc (hft.correctAtF hc')⟩

/-- **Under eq. (14.15), a set malignant for a truncated exRec is malignant for the untruncated
exRec** (blocks prepared at the first location). -/
theorem Malignant.untruncate (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (hS : P.Malignant j cut S) :
    P.Malignant j (fun _ => false) S := by
  obtain ⟨Φ, r, rfl, hc⟩ := hS
  obtain ⟨Φ', r', hΦ', hft⟩ := r.exists_freeTrail h j cut
  exact ⟨Φ', r', hΦ', fun hc' => hc (hft.correctAt hc')⟩

theorem anyMalF_iff (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)}
    {S : Finset (Site n Lk Le Lg)} : P.AnyMalF j S ↔ P.MalignantF j (fun _ => false) S :=
  ⟨fun ⟨_, hc⟩ => hc.untruncate h, fun hc => ⟨_, hc⟩⟩

theorem anyMal_iff (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)}
    {S : Finset (Site n Lk Le Lg)} : P.AnyMal j S ↔ P.Malignant j (fun _ => false) S :=
  ⟨fun ⟨_, hc⟩ => hc.untruncate h, fun hc => ⟨_, hc⟩⟩

variable (P)

open scoped Classical in
/-- **The book's minimal malignant sets** of the location `j` (Gottesman, eq. (14.42)), per-block
preparation: the minimal sets of locations malignant for the untruncated exRec of `j`. -/
noncomputable def bookMinMalF (j : Fin (n + 2)) : Finset (Finset (Site n Lk Le Lg)) :=
  (Λ.W.exRec j fun _ => false).powerset.filter fun M =>
    P.MalignantF j (fun _ => false) M ∧ ∀ M' ⊂ M, ¬ P.MalignantF j (fun _ => false) M'

open scoped Classical in
/-- **The book's minimal malignant sets** of the location `j` (Gottesman, eq. (14.42)), blocks
prepared at the first location. -/
noncomputable def bookMinMal (j : Fin (n + 2)) : Finset (Finset (Site n Lk Le Lg)) :=
  (Λ.W.exRec j fun _ => false).powerset.filter fun M =>
    P.Malignant j (fun _ => false) M ∧ ∀ M' ⊂ M, ¬ P.Malignant j (fun _ => false) M'

variable {P}

/-- **The family of the level reduction is the book's under eq. (14.15)** (per-block
preparation). -/
theorem minMalF_eq_bookMinMalF (h : P.HasIdealFaultFreeEC) (j : Fin (n + 2)) :
    P.minMalF j = P.bookMinMalF j := by
  classical
  unfold minMalF bookMinMalF
  refine filter_congr fun M _ => ?_
  simp only [anyMalF_iff h]

/-- **The family of the level reduction is the book's under eq. (14.15)** (blocks prepared at
the first location). -/
theorem minMal_eq_bookMinMal (h : P.HasIdealFaultFreeEC) (j : Fin (n + 2)) :
    P.minMal j = P.bookMinMal j := by
  classical
  unfold minMal bookMinMal
  refine filter_congr fun M _ => ?_
  simp only [anyMal_iff h]

/-- **Theorem 14.6 with the family of eq. (14.42) as printed, under eq. (14.15)** (Gottesman,
p. 267): if the exRecs with at most `t` faults are correct and a fault-free EC gadget followed by
the \*-decoder is the \*-decoder, every adversarial local stochastic noise `ν` on `FT(C)` is
simulated, with the same outcome distribution, by an adversarial local stochastic noise on `C`
whose rate at `j` is the sum over the minimal malignant sets `M` of the untruncated exRec of `j`
of `∏_{l ∈ M} p_l`. -/
theorem exists_reduced_noise_bookMinMalF [Fintype Out] [DecidableEq Out] {t : ℕ}
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (h : P.HasIdealFaultFreeEC) {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftNoisyF _ hP not_countBad_empty) I) :
    ∃ ν' : AdvNoise (C.noisy R) I, ν'.out = ν.out ∧
      (∀ j, ν'.rate j = ∑ M ∈ P.bookMinMalF j, ∏ l ∈ M, ν.rate l) ∧
      ∀ j, ∀ M ∈ P.bookMinMalF j, t + 1 ≤ M.card ∧ M ⊆ (Λ.W.exRec j fun _ => false) := by
  obtain ⟨ν', h1, h2, h3⟩ := exists_reduced_noise_minMalF hP ν
  exact ⟨ν', h1, fun j => by rw [h2, minMalF_eq_bookMinMalF h],
    fun j M hM => h3 j M (by rwa [minMalF_eq_bookMinMalF h])⟩

end MBSim

/-! ### Non-vacuity: the bare simulation -/

namespace BareMB

open HilbertStrip

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B] {Lb : B → Type} [∀ b, Fintype (Lb b)]
  [∀ b, DecidableEq (Lb b)] {Out : Type} (C : StripCircuit n (∀ b, Lb b) Out) {Lk : Type}
  (Λ : Layout n B Lk) (Le Lg : Type)

-- SKEL unit=g14.hm_untrunc size=S route=K := the single Kraus operator 1, E := 1
/-- **The bare simulation satisfies eq. (14.15)**: its fault-free wait locations are the
identity. -/
theorem bareSim_hasIdealFaultFreeEC : (bareSim C Λ Le Lg).HasIdealFaultFreeEC := by
  sorry

end BareMB

end HilbertMB
