/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.ExRec
/-!
# Error correction of classical blocks: correct up to operators diagonal in the bit

Gottesman, Section 15.3.1, p. 287: phase errors on the classical data do not matter, and a
classical code does not correct them. The EC gadget of a block holding a bit consists of
classical gates, which read the bits they act on; a location that is ideal up to operators
diagonal in the bits it reads (`KFam.CohIdealOn`) may apply a phase depending on the encoded
bit. So the EC gadget of a classical block does not satisfy the ECCP with the logical identity
(`BlockCode.IsECb`): on filtered inputs it acts as an operator **diagonal in the logical
basis**, `∑ₗ |l⟩⟨l| ⊗ A l` (`BlockCode.IsECd`).

This file repeats Theorem 14.1 up to the labels (`BlockCode.mbSimCoh_correctL`) with this
weaker property for the blocks marked classical by `cl`. The rectangle of a location is still
correct up to the labels if the Kraus operators of its ideal channel absorb the projectors on
the values of its classical blocks (`hout`): the ideal channel reads the classical data it
writes.

## Main definitions

* `BlockCode.IsECd`: ECRP, and ECCP up to operators diagonal in the logical basis.
* `BlockCode.IsECx Q cl b`: `IsECd` for the block `b`, and `IsECb` if `b` is not classical.
* `BlockCode.clProj cl S u`: the projector on the values `u` of the classical blocks of `S`.
* `BlockCode.mbSimCohX Q cl C Λ t Le Lg σ0`: the simulation.

## Main statements

* `BlockCode.ecLayerX_correct`, `BlockCode.rectX_correct`, `BlockCode.mbSimCohX_correctL`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.17, 10.18, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace BlockCode

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]

/-- **ECRP, and ECCP up to operators diagonal in the logical basis** (Gottesman, Definitions
10.17 and 10.18 with Section 15.3.1), in decoded coordinates: a Kraus operator `N` with `s ≤ t`
faults outputs `s`-filtered states, and on `r`-filtered inputs with `r + s ≤ t` it acts as
`∑ₗ |l⟩⟨l| ⊗ A l`: it keeps every logical basis state, with an operator on the syndrome
register depending on it. -/
structure IsECd (Q : BlockCode Y Lb Rb) (t : ℕ) (N : Matrix Y Y ℂ) (s : ℕ) : Prop where
  ecrp : s ≤ t → ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt s) * (Q.D * N * Q.Dᴴ) = Q.D * N * Q.Dᴴ
  eccp : ∀ r, r + s ≤ t → ∃ A : Lb → Matrix Rb Rb ℂ,
    Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = ∑ l, Matrix.single l l 1 ⊗ₖ A l

/-- The ECRP and ECCP imply the ECCP up to operators diagonal in the logical basis. -/
theorem IsECb.isECd {Q : BlockCode Y Lb Rb} {t : ℕ} {N : Matrix Y Y ℂ} {s : ℕ}
    (h : Q.IsECb t N s) : Q.IsECd t N s := by
  refine ⟨h.ecrp, fun r hr => ?_⟩
  obtain ⟨A, hA⟩ := h.eccp r hr
  refine ⟨fun _ => A, ?_⟩
  rw [hA, ← KFam.sum_kronecker_left]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.sum_apply, Matrix.single_apply]
  · have : ∀ x, ¬(x = i ∧ x = j) := fun x hx => hij (hx.1.symm.trans hx.2)
    simp [Matrix.sum_apply, hij, this]

variable (Q : B → BlockCode Y Lb Rb) (cl : B → Bool)

/-- **The EC property of the block `b`**, classical or not: the ECRP and the ECCP up to
operators diagonal in the logical basis, and the ECCP if the block is not classical. -/
def IsECx (b : B) (t : ℕ) (N : Matrix Y Y ℂ) (s : ℕ) : Prop :=
  (Q b).IsECd t N s ∧ (cl b = false → (Q b).IsECb t N s)

omit [Fintype B] [DecidableEq B] in
variable {Q cl} in
theorem IsECb.isECx {b : B} {t : ℕ} {N : Matrix Y Y ℂ} {s : ℕ} (h : (Q b).IsECb t N s) :
    IsECx Q cl b t N s :=
  ⟨h.isECd, fun _ => h⟩

/-- **The projector on the values `u` of the classical blocks of `S`.** -/
def clProj (S : Finset B) (u : B → Lb) : Matrix (B → Lb) (B → Lb) ℂ :=
  Matrix.diagonal fun x => if ∀ b ∈ S, cl b = true → x b = u b then 1 else 0

omit [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Rb] [DecidableEq Rb] in
/-- An entry of an operator diagonal in the logical basis, `∑ₗ |l⟩⟨l| ⊗ A l`. -/
theorem sum_single_kronecker_apply (A : Lb → Matrix Rb Rb ℂ) (a b : Lb) (r r' : Rb) :
    (∑ l, Matrix.single l l (1 : ℂ) ⊗ₖ A l) (a, r) (b, r') = if a = b then A a r r' else 0 := by
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  · intro l _ hl
    simp [hl]
  · simp

/-- **A layer of EC gadgets on distinct blocks, some of them classical, is diagonal in the
values of the classical blocks on filtered inputs**: if every factor of `⨂ c, K c` is the
identity or an EC gadget of a block of `S` with `s'` faults and `m + s' ≤ t`, then on the
states passing the filter `m` on every block of `S` the layer acts as
`∑ᵤ P u ⊗ A u`, `P u` the projector on the values `u` of the classical blocks of `S`. -/
theorem ecLayerX_correct {t : ℕ} {S : Finset B} {m : ℕ} (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', m + s' ≤ t ∧ IsECx Q cl c t (K c) s')) :
    ∃ (J : Finset (B → Lb)) (A : (B → Lb) → Matrix (B → Rb) (B → Rb) ℂ),
      fDec Q * piKron K * (fDec Q)ᴴ *
        ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S fun _ => m) =
      ∑ u ∈ J, clProj cl S u ⊗ₖ A u := by
  classical
  have hsingle : ∀ A : Matrix Rb Rb ℂ,
      (1 : Matrix Lb Lb ℂ) ⊗ₖ A = ∑ l, Matrix.single l l 1 ⊗ₖ A := fun A => by
    rw [← KFam.sum_kronecker_left, Matrix.sum_single_one]
  have hc : ∀ c, ∃ A : Lb → Matrix Rb Rb ℂ, (Q c).D * K c * (Q c).Dᴴ *
      ((1 : Matrix Lb Lb ℂ) ⊗ₖ (if c ∈ S then (Q c).filt m else 1)) =
        ∑ l, Matrix.single l l 1 ⊗ₖ A l ∧ (¬(c ∈ S ∧ cl c = true) → ∀ l l', A l = A l') := by
    intro c
    rcases hK c with h1 | ⟨hcS, s', hs', hEC⟩
    · refine ⟨fun _ => if c ∈ S then (Q c).filt m else 1, ?_, fun _ _ _ => rfl⟩
      rw [h1, Matrix.mul_one, (Q c).D_unitary, Matrix.one_mul, hsingle]
    · rw [ite_eq_left hcS]
      by_cases hcl : cl c = true
      · obtain ⟨A, hA⟩ := hEC.1.eccp m hs'
        exact ⟨A, hA, fun h => (h ⟨hcS, hcl⟩).elim⟩
      · obtain ⟨A, hA⟩ := (hEC.2 (Bool.eq_false_iff.2 hcl)).eccp m hs'
        exact ⟨fun _ => A, hA.trans (hsingle A), fun _ _ _ => rfl⟩
  choose A hA hAc using hc
  rcases isEmpty_or_nonempty (B → Lb) with hE | hN
  · refine ⟨∅, fun _ => 0, ?_⟩
    ext ⟨x, _⟩ _
    exact isEmptyElim x
  obtain ⟨u₀⟩ := hN
  set π : (B → Lb) → B → Lb := fun x b => if b ∈ S ∧ cl b = true then x b else u₀ b with hπ
  refine ⟨univ.image π, fun u => piKron fun c => A c (u c), ?_⟩
  rw [fDec_conj, one_kronecker_fFilt, submatrix_mul_equiv, piKron_conjTranspose, piKron_mul,
    piKron_mul, piKron_mul]
  simp only [hA]
  ext ⟨x, q⟩ ⟨y, q'⟩
  change (∏ c, (∑ l, Matrix.single l l (1 : ℂ) ⊗ₖ A c l) (x c, q c) (y c, q' c)) = _
  simp only [sum_single_kronecker_apply]
  rw [Finset.prod_ite_zero]
  simp only [Matrix.sum_apply, kroneckerMap_apply, piKron_apply, clProj]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left fun _ _ => rfl, Finset.sum_eq_single_of_mem (π x)
      (Finset.mem_image_of_mem π (Finset.mem_univ x))]
    · rw [diagonal_apply_eq, ite_eq_left fun b hb hcl => by simp [hπ, hb, hcl], one_mul]
      refine Finset.prod_congr rfl fun c _ => ?_
      by_cases hc : c ∈ S ∧ cl c = true
      · simp only [hπ, ite_eq_left hc]
      · rw [hAc c hc (π x c) (x c)]
    · intro u hu hne
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hu
      rw [diagonal_apply_eq, ite_eq_right ?_, zero_mul]
      intro hcond
      refine hne (funext fun b => ?_)
      have hb := hcond b
      simp only [hπ] at hb ⊢
      split_ifs with hb'
      · exact (ite_eq_left hb').symm.trans (hb hb'.1 hb'.2).symm
      · rfl
  · rw [ite_eq_right fun h => hxy (funext fun c => h c (Finset.mem_univ c))]
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    rw [diagonal_apply_ne _ hxy, zero_mul]

/-- **Theorem 14.1 for a rectangle of several blocks, some of them classical, up to the
labels**: as `BlockCode.rectF_correct`, the trailing EC gadgets of the classical blocks being
correct up to operators diagonal in the logical basis, if the Kraus operators of the ideal
channel `G` absorb the projectors on the values of the classical blocks of `S`. -/
theorem rectX_correct {t : ℕ} {S : Finset B} {G : KFam (B → Lb)}
    {G₁ : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (hG : IsGaCoh Q t S G G₁ s)
    (hout : ∀ u g, clProj cl S u * G.op g ∈ Submodule.span ℂ (Set.range G.op)) {r : B → ℕ}
    (hr : ∑ b ∈ S, r b + s ≤ t) (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨
      (c ∈ S ∧ ∃ s', ∑ b ∈ S, r b + s + s' ≤ t ∧ IsECx Q cl c t (K c) s')) :
    ∃ A : G.idx → Matrix (B → Rb) (B → Rb) ℂ, fDec Q * (piKron K * G₁) * (fDec Q)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) = ∑ g, G.op g ⊗ₖ A g := by
  obtain ⟨A, hA⟩ := hG.gcp r hr
  obtain ⟨J, A', hA'⟩ := ecLayerX_correct Q cl (S := S) (m := ∑ b ∈ S, r b + s) K hK
  have hc : ∀ u g, ∃ c : G.idx → ℂ, clProj cl S u * G.op g = ∑ h, c h • G.op h := fun u g => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hout u g)
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  refine ⟨fun h => ∑ u ∈ J, ∑ g, c u g h • (A' u * A g), ?_⟩
  rw [fDec_conj_mul, Matrix.mul_assoc, ← hG.gpp r hr, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hA', Matrix.mul_assoc, hA, Finset.sum_mul]
  simp only [Finset.mul_sum, ← mul_kronecker_mul, hc, KFam.sum_kronecker_left, smul_kronecker,
    HilbertExRec.kronecker_sum, kronecker_smul]
  exact (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans Finset.sum_comm

/-- **The simulation `FT(C)` of a channel circuit by blocks with the codes `Q b`, the blocks
`cl` classical, up to the labels**: as `BlockCode.mbSimCoh`, the EC gadget of a link of a
classical block satisfying the ECRP and the ECCP up to operators diagonal in the logical
basis. -/
noncomputable def mbSimCohX {n : ℕ} {Out : Type} (C : ChCircuit n (B → Lb) Out) {Lk : Type}
    (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) (σ0 : Matrix (B → Rb) (B → Rb) ℂ)
    (hσ0 : σ0.PosSemidef) (hσ1 : σ0.trace = 1) :
    MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg where
  dec := fDec Q
  dec_isometry := fDec_isometry Q
  dec_unitary := fDec_unitary Q
  initState := (fDec Q)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * fDec Q
  initEnv := σ0
  initEnv_psd := hσ0
  initEnv_trace := hσ1
  dec_initState := by
    simp only [← Matrix.mul_assoc, fDec_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, fDec_unitary, Matrix.mul_one]
    rfl
  admEC k Fs K := K.IsTP ∧
    ∀ a, ∃ N, K.op a = place1 (Λ.lblk k) N ∧ IsECx Q cl (Λ.lblk k) t N Fs.card
  admGad j Fs K := K.IsTP ∧ ∀ a, IsGaCoh Q t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  isTP_of_admEC _ _ _ h := h.1
  isTP_of_admGad _ _ _ h := h.1
  supp_of_admEC k _ _ h a := by
    obtain ⟨N, hN, -⟩ := h.2 a
    rw [hN]
    exact isSupportedOn_place1 _ _
  supp_of_admGad _ _ _ h a := (h.2 a).supp

variable {n : ℕ} {Out : Type} {C : ChCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk]
  [DecidableEq Lk] {Λ : Layout n B Lk} {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] {σ0 : Matrix (B → Rb) (B → Rb) ℂ} {hσ0 : σ0.PosSemidef}
  {hσ1 : σ0.trace = 1}

/-- **Theorem 14.1 for blocks with different codes, up to the labels, with local filters**
(Gottesman, Theorem 14.1, eqs. (14.9)–(14.14), with Section 15.3.1): for the simulation of a
channel circuit by blocks with the codes `Q b` and any initial syndrome state passing the
`0`-filters, every exRec with at most `t` faults is correct up to the labels: every Kraus
operator of its rectangle acts on the inputs passing the filters of its leading EC gadgets and
fresh blocks as a sum over the labels of the Kraus operators of the ideal channel times
operators on the syndromes, the syndrome filter acting on the blocks of the location only. -/
theorem mbSimCohX_correctL (hff : Λ.FedOrFresh)
    (hσf : ∀ b, place1 b ((Q b).filt 0) * σ0 = σ0)
    (hout : ∀ j u g, clProj cl (Λ.blk j) u * (C.gate j).op g ∈
      Submodule.span ℂ (Set.range (C.gate j).op)) :
    (mbSimCohX Q cl C Λ t Le Lg σ0 hσ0 hσ1).CorrectCohL
      (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) :=
  fun _ r _ _ hgood =>
    have hc := Layout.fewFaults_of_not_countBad hgood
    exists_cohGoodData_of_fewFaults Q rfl rfl hσf hff
      (p := fun b N s => IsECx Q cl b t N s) (fun _ _ _ hs h => h.1.ecrp hs) r hc
      (fun k => (r.ec_adm k).2) (r.gad_adm _).2 fun K hG hK =>
        rectX_correct Q cl hG (hout _) hc.1 K hK

end BlockCode

end HilbertMB
