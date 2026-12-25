/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordStatDist

/-!
# Lemma 15.7 in operator form: removing the bath

`FTQCLean.FT.Tower.CoherentCliffordStatDist` proves Theorem 15.5 as a statistical distance for
every Clifford circuit whose decoded good part is the ideal output tensored with junk
(`QCoh.DecodesIdeal`, the operator form of Lemma 15.7 as seen by the readout). That property is
about the noisy state: it involves the bath and the noise. This file reduces it to a property of
the **ideal tower alone**, with no bath and no noise amplitude, and proves it for every circuit at
level `0` and for every circuit with a deterministic answer at every level.

## The fault runs

A *fault run* of the level-`L` circuit `D` on a fault path `Φ` (`QCoh.runC`, `QCoh.Frames`) is the
amplitude vector on registers and qubits (no bath) of `D` with its ideal instrument at the
locations outside `Φ` and an arbitrary operator, local to the qubits of the location and its cell,
at the locations of `Φ`: it is the fault-path operator `W_Φ` of a bath-free coherent noise. A run
is *good* (`QCoh.goodRuns`) if its fault path has an empty level-`0` image (`QCoh.cbadS`).

## Main statements

* `QCoh.pathOp_mem_span_runC` (**Lemma 15.6 in operator form, with the bath split off**): if the
  ideal parts of the noise act on the bath independently of the outcome (`QCoh.QNoise.BathIndep`:
  the ideal operation tensored with the bath's own dynamics, as in eq. (15.33)), the fault-path
  operator `W_Φ` maps `|0⟩ ⊗ |0…0⟩ ⊗ h₀` into the span of the vectors `ξ ⊗ h`, `ξ` a fault run on
  `Φ` and `h` a bath vector.
* `QCoh.outDistQ_sum_tensV`: the outcome distribution of `∑ᵢ ξᵢ ⊗ hᵢ` is
  `∑ᵢⱼ ⟨hᵢ, hⱼ⟩ Gram_o(ξᵢ, ξⱼ)`, with the Gram form `Gram_o(ξ, ξ') = ∑_{p ↦ o} ξ̄_p ξ'_p`
  (`QCoh.gramQ`).
* `QCoh.GramDecodes` (**Lemma 15.7 in Gram form**: the \*-decoder separates the ideal output from
  the junk, bath-free): for any two good fault runs `ξ, ξ'`, `Gram_o(ξ, ξ') = c P_C(o)` for a
  constant `c`.
* `QCoh.decodesIdeal_of_gramDecodes`: the Gram form gives the operator form `DecodesIdeal` for
  every bath and every coherent noise with outcome-independent ideal bath dynamics; and
  `QCoh.statDist_tower_le_of_gramDecodes` (**Theorem 15.5 as a statistical distance** from the
  Gram form).
* `QCoh.gramQ_ideal` (**the Born rule for the ideal run**): the ideal fault run has the ideal
  Born-rule outcome distribution, `Gram_o(ξ₀, ξ₀) = P_C(o)`; hence `QCoh.gramDecodes_zero`: the
  Gram form holds at level `0` for every Clifford circuit (random outcomes included).
* `QCoh.bornLaw_pos_of_runC_ne_zero` (Lemma 14.5 for fault runs) and `QCoh.gramDecodes_of_det`:
  the Gram form holds at every level for a deterministic answer.
* `QCoh.rotNoise_bathIndep`: the coherent over-rotations satisfy the bath hypothesis.

## What remains

`QCoh.GramDecodes C L` for `L ≥ 1` and circuits with random outcomes. It is a statement about the
ideal Steane tower with coherent local faults on good fault paths, without bath or noise
amplitude; it is the content of the book's \*-decoder argument (eq. (15.67)) and needs the
stabilizer structure of the ideal level-`L` state (the decoded junk of two good fault patterns must
not depend on the logical branch). The library's frame semantics (`STower.frame_simS`,
`STower.bornLaw_sft`) controls the diagonal terms `ξ = ξ'` with Pauli faults only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2 (eq. (15.33)), Section 15.8.3 (Theorem 15.5, Lemmas 15.6, 15.7, eq. (15.67)),
Lemma 14.5.
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

/-! ### Product vectors with the bath and their outcome distributions -/

section Tens

variable {X : Type} [Fintype X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The product `ξ ⊗ h` of an amplitude vector of the computer and a bath vector. -/
def tensV (ξ : X → ℂ) (h : H) : StateSp X H :=
  WithLp.toLp 2 fun p => ξ p • h

omit [Fintype X] in
theorem tensV_apply (ξ : X → ℂ) (h : H) (p : X) : tensV ξ h p = ξ p • h := rfl

omit [Fintype X] in
theorem smul_tensV (c : ℂ) (ξ : X → ℂ) (h : H) : c • tensV ξ h = tensV ξ (c • h) := by
  ext p
  simp only [PiLp.smul_apply, tensV_apply, smul_comm c (ξ p) h]

omit [Fintype X] [InnerProductSpace ℂ H] in
theorem sum_apply_X {ι : Type*} (s : Finset ι) (f : ι → StateSp X H) (p : X) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, PiLp.add_apply, ih]

/-- **The Gram form on the outcome `o`**: `∑_{p ↦ o} ξ̄_p ξ'_p`. -/
def gramQ {Out : Type} [DecidableEq Out] (f : X → Out) (ξ ξ' : X → ℂ) (o : Out) : ℂ :=
  ∑ p with f p = o, star (ξ p) * ξ' p

omit [Fintype X] in
theorem norm_sq_sum_smul {n : ℕ} (a : Fin n → ℂ) (h : Fin n → H) :
    (((‖∑ i, a i • h i‖ ^ 2 : ℝ)) : ℂ) =
      ∑ i, ∑ j, star (a i) * a j * inner ℂ (h i) (h j) := by
  have e : (((‖∑ i, a i • h i‖ ^ 2 : ℝ)) : ℂ) = inner ℂ (∑ i, a i • h i) (∑ i, a i • h i) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [e, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, ← mul_assoc]
  rfl

/-- **The outcome distribution of a superposition of product vectors**:
`∑ᵢⱼ ⟨hᵢ, hⱼ⟩ Gram_o(ξᵢ, ξⱼ)`. -/
theorem outDistQ_sum_tensV {Out : Type} [DecidableEq Out] (f : X → Out) {n : ℕ}
    (ξ : Fin n → X → ℂ) (h : Fin n → H) (o : Out) :
    ((outDistQ f (∑ i, tensV (ξ i) (h i)) o : ℝ) : ℂ) =
      ∑ i, ∑ j, inner ℂ (h i) (h j) * gramQ f (ξ i) (ξ j) o := by
  unfold outDistQ gramQ
  push_cast
  have e : ∀ p, ((‖(∑ i, tensV (ξ i) (h i)) p‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, star (ξ i p) * ξ j p * inner ℂ (h i) (h j) := fun p => by
    rw [sum_apply_X]
    simp only [tensV_apply]
    exact norm_sq_sum_smul _ _
  push_cast at e
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

omit [Fintype X] in
/-- **The span of product vectors**: every vector in the span of the `ξ ⊗ h`, `ξ ∈ S`, is a
finite sum `∑ᵢ ξᵢ ⊗ hᵢ` with `ξᵢ ∈ S`. -/
theorem exists_sum_tensV {S : Set (X → ℂ)} {v : StateSp X H}
    (hv : v ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h}) :
    ∃ (n : ℕ) (ξ : Fin n → X → ℂ) (h : Fin n → H), (∀ i, ξ i ∈ S) ∧
      v = ∑ i, tensV (ξ i) (h i) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨ξ, hξ, h, rfl⟩ := hw
    exact ⟨1, fun _ => ξ, fun _ => h, fun _ => hξ, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨n, ξ, h, hξ, rfl⟩ := hv
    obtain ⟨n', ξ', h', hξ', rfl⟩ := hw
    refine ⟨n + n', Fin.append ξ ξ', Fin.append h h', fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hξ i
      · rw [Fin.append_right]
        exact hξ' i
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  | smul c v _ hv =>
    obtain ⟨n, ξ, h, hξ, rfl⟩ := hv
    exact ⟨n, ξ, fun i => c • h i, hξ, by rw [smul_sum]; simp only [smul_tensV]⟩

/-- **Gram form gives the operator form**: if every pair of vectors of `S` has a Gram form
proportional to `P`, every vector in the span of the `ξ ⊗ h`, `ξ ∈ S`, has an outcome
distribution proportional to `P`, whatever the bath vectors. -/
theorem factor_of_gram {Out : Type} [DecidableEq Out] (f : X → Out) {P : Out → ℝ}
    {S : Set (X → ℂ)} (hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ o, gramQ f ξ ξ' o = c * P o)
    {v : StateSp X H} (hv : v ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h}) :
    ∃ κ : ℝ, ∀ o, outDistQ f v o = κ * P o := by
  obtain ⟨n, ξ, h, hξ, rfl⟩ := exists_sum_tensV hv
  have hc : ∀ i j, ∃ c : ℂ, ∀ o, gramQ f (ξ i) (ξ j) o = c * P o := fun i j =>
    hS _ (hξ i) _ (hξ j)
  choose c hc using hc
  refine ⟨(∑ i, ∑ j, inner ℂ (h i) (h j) * c i j).re, fun o => ?_⟩
  have e := outDistQ_sum_tensV f ξ h o
  simp only [hc] at e
  have e' : ((outDistQ f (∑ i, tensV (ξ i) (h i)) o : ℝ) : ℂ) =
      (∑ i, ∑ j, inner ℂ (h i) (h j) * c i j) * (P o : ℂ) := by
    rw [e, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have := congrArg Complex.re e'
  rwa [Complex.ofReal_re, Complex.re_mul_ofReal] at this

end Tens

/-! ### Fault runs -/

section Runs

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bath-free action of a location writing its cell `l` with the operators `M b`. -/
def slotC (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (ξ : Cfg L Q → ℂ) : Cfg L Q → ℂ :=
  fun p => ∑ y, M (p.1 l) p.2 y * ξ (Function.update p.1 l false, y)

/-- A location whose bath operator does not depend on the outcome acts on a product vector as
the bath-free location on the computer and the bath operator on the bath. -/
theorem slotOp_tensV_const (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (A : H →L[ℂ] H)
    (ξ : Cfg L Q → ℂ) (h : H) :
    slotOp l M (fun _ => A) (tensV ξ h) = tensV (slotC l M ξ) (A h) := by
  ext p
  rw [slotOp_apply, tensV_apply, slotC, sum_smul]
  refine sum_congr rfl fun y _ => ?_
  rw [tensV_apply, map_smul, smul_smul]

/-- A location with outcome-dependent bath operators splits into its two outcomes. -/
theorem slotOp_tensV (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : Bool → H →L[ℂ] H)
    (ξ : Cfg L Q → ℂ) (h : H) :
    slotOp l M E (tensV ξ h) =
      ∑ b₀ : Bool, tensV (slotC l (fun b => if b = b₀ then M b else 0) ξ) (E b₀ h) := by
  ext p
  rw [slotOp_apply, sum_apply_X, Fintype.sum_bool]
  simp only [tensV_apply, slotC, map_smul]
  cases p.1 l <;> simp [sum_smul, smul_smul]

/-- The amplitude vector of the initial state: clear register, all qubits in `|0⟩`. -/
def cfg0 : Cfg L Q → ℂ := fun p => if p = ((0 : L → Bool), (0 : Q → F2)) then 1 else 0

theorem initVec_eq_tensV (h₀ : H) : initVec L Q h₀ = tensV cfg0 h₀ := by
  ext p
  rw [initVec, vec_apply, tensV_apply, cfg0]
  obtain ⟨s, u⟩ := p
  by_cases hs : s = 0
  · by_cases hu : u = 0
    · simp [hs, hu]
    · simp [hs, hu]
  · simp [hs]

/-- **The fault run** of the program `P` with the location operators `M l`: the bath-free
amplitude vector after `P`, from the initial state. -/
def runC (P : List (L × Op Q)) (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) : Cfg L Q → ℂ :=
  P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) cfg0

theorem runC_snoc (P : List (L × Op Q)) (x : L × Op Q)
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    runC (P ++ [x]) M = slotC x.1 (M x.1) (runC P M) := by
  simp [runC, List.foldl_append]

theorem runC_congr {P : List (L × Op Q)} {M M' : L → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (h : ∀ x ∈ P, M x.1 = M' x.1) : runC P M = runC P M' :=
  foldl_congr_mem (fun x hx _ => by rw [h x hx]) cfg0

/-- The product of locations with idle bath maps `ξ ⊗ h` to the fault run tensored with `h`. -/
theorem prod_slotOp_tensV (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (h : H) :
    ∀ P : List (L × Op Q),
      (P.map fun x => (slotOp x.1 (M x.1) (fun _ => ContinuousLinearMap.id ℂ H) :
        CoherentTower.Op (Cfg L Q) H)).reverse.prod (tensV cfg0 h) = tensV (runC P M) h := by
  intro P
  induction P using List.reverseRecOn with
  | nil => simp [runC]
  | append_singleton P x ih =>
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, List.prod_cons, mul_apply_eq_comp, ih,
      slotOp_tensV_const, ContinuousLinearMap.id_apply, runC_snoc]

end Runs

/-! ### The fault-path operators are superpositions of fault runs tensored with the bath -/

section Paths

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The fault runs on the fault path `Φ`**: location operators that are the ideal instrument
outside `Φ` and local to the qubits of the location (with its cell) on `Φ`. -/
def Frames (D : STower.Circuit Out) (Φ : Finset D.L) :
    Set (D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) :=
  {M | ∀ x ∈ D.prog, (x.1 ∉ Φ → M x.1 = idealK D x) ∧
    (x.1 ∈ Φ → ∀ b, IsLocalMat (opSupp x.2) (M x.1 b))}

/-- The ideal location operators. -/
noncomputable def idealM (D : STower.Circuit Out) : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  fun l => idealK D (l, opOf D l)

theorem idealM_eq (D : STower.Circuit Out) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    idealM D x.1 = idealK D x := by
  unfold idealM
  rw [opOf_eq D hx]

theorem idealM_mem_frames (D : STower.Circuit Out) (Φ : Finset D.L) : idealM D ∈ Frames D Φ :=
  fun x hx => ⟨fun _ => idealM_eq D hx, fun _ b => by
    rw [idealM_eq D hx]
    exact isLocalMat_skraus _ _ _ _ _ _⟩

/-- **The ideal parts act on the bath independently of the outcome**: each is the ideal
instrument on register and qubits tensored with a bath operator (the bath's own dynamics, with
memory), as in the purified model of eq. (15.33). -/
def QNoise.BathIndep {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) : Prop :=
  ∀ x ∈ D.prog, ∃ A : H →L[ℂ] H, N.G x.1 = slotOp x.1 (idealK D x) (fun _ => A)

/-- The coherent over-rotations act on the bath independently of the outcome (trivially). -/
theorem rotNoise_bathIndep (D : STower.Circuit Out) (θ : ℝ) :
    (rotNoise (H := H) D θ).BathIndep := by
  intro x hx
  refine ⟨ContinuousLinearMap.id ℂ H, ?_⟩
  calc (rotNoise (H := H) D θ).G x.1 = slotOp x.1 (fun b => idealK D (x.1, opOf D x.1) b)
        (fun _ => ContinuousLinearMap.id ℂ H) := rfl
    _ = _ := by rw [opOf_eq D hx]

/-- The span of the fault runs of the prefix `P` on `Φ`, tensored with bath vectors. -/
def runSpan (D : STower.Circuit Out) (Φ : Finset D.L) (P : List (D.L × Op D.Q)) :
    Submodule ℂ (StateSp (Cfg D.L D.Q) H) :=
  Submodule.span ℂ {w | ∃ ξ ∈ (fun M => runC P M) '' Frames D Φ, ∃ h : H, w = tensV ξ h}

/-- An ideal location keeps the fault-run form. -/
theorem ideal_step_runC {D : STower.Circuit Out} {Φ : Finset D.L} {P : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (hxp : x ∈ D.prog) (hxΦ : x.1 ∉ Φ) (A : H →L[ℂ] H)
    {v : StateSp (Cfg D.L D.Q) H} (hv : v ∈ runSpan (H := H) D Φ P) :
    slotOp x.1 (idealK D x) (fun _ => A) v ∈ runSpan (H := H) D Φ (P ++ [x]) := by
  refine map_mem_span (slotOp x.1 (idealK D x) (fun _ => A) :
    CoherentTower.Op (Cfg D.L D.Q) H).toLinearMap (fun w hw => ?_) hv
  obtain ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨runC (P ++ [x]) M, ⟨M, hM, rfl⟩, A h, ?_⟩
  change slotOp x.1 (idealK D x) (fun _ => A) (tensV (runC P M) h) = _
  rw [slotOp_tensV_const, runC_snoc, (hM x hxp).1 hxΦ]

/-- A faulty location is a combination of fault runs: its two outcomes split off with their bath
operators. -/
theorem fault_step_runC {D : STower.Circuit Out} {Φ : Finset D.L} {P : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (hxp : x ∈ D.prog) (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ)
    (M₁ : Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (hM₁ : ∀ b, IsLocalMat (opSupp x.2) (M₁ b))
    (E : Bool → H →L[ℂ] H) {v : StateSp (Cfg D.L D.Q) H} (hv : v ∈ runSpan (H := H) D Φ P) :
    slotOp x.1 M₁ E v ∈ runSpan (H := H) D Φ (P ++ [x]) := by
  refine map_mem_span (slotOp x.1 M₁ E : CoherentTower.Op (Cfg D.L D.Q) H).toLinearMap
    (fun w hw => ?_) hv
  obtain ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩ := hw
  change slotOp x.1 M₁ E (tensV (runC P M) h) ∈ _
  rw [slotOp_tensV]
  refine Submodule.sum_mem _ fun b₀ _ => Submodule.subset_span ?_
  set M' := Function.update M x.1 (fun b => if b = b₀ then M₁ b else 0) with hM'
  refine ⟨runC (P ++ [x]) M', ⟨M', fun y hy => ⟨fun hyΦ => ?_, fun hyΦ b => ?_⟩, rfl⟩,
    E b₀ h, ?_⟩
  · have hne : y.1 ≠ x.1 := fun h => hyΦ (h ▸ hxΦ)
    rw [hM', Function.update_of_ne hne]
    exact (hM y hy).1 hyΦ
  · by_cases hyx : y.1 = x.1
    · have hyx' : y = x := List.inj_on_of_nodup_map D.nodup hy hxp hyx
      subst hyx'
      rw [hM', Function.update_self]
      split_ifs
      · exact hM₁ b
      · exact isLocalMat_zero _
    · rw [hM', Function.update_of_ne hyx]
      exact (hM y hy).2 hyΦ b
  · rw [runC_snoc, hM', Function.update_self,
      runC_congr (M' := M) fun z hz => Function.update_of_ne (ne_of_not_mem_fst hx hz) _ _]

/-- **Lemma 15.6 in operator form, with the bath split off** (prefix form). -/
theorem prod_mem_runSpan {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (hB : N.BathIndep) (Φ : Finset D.L) (h₀ : H) :
    ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      (P.map fun x => Φ.piecewise (fun l => N.V l - N.G l) N.G x.1).reverse.prod
        (initVec D.L D.Q h₀) ∈ runSpan (H := H) D Φ P := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _
    rw [List.map_nil, List.reverse_nil, List.prod_nil, one_apply_eq_self, initVec_eq_tensV]
    exact Submodule.subset_span ⟨cfg0, ⟨idealM D, idealM_mem_frames D Φ, rfl⟩, h₀, rfl⟩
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
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, List.prod_cons, mul_apply_eq_comp]
    by_cases hxΦ : x.1 ∈ Φ
    · rw [Finset.piecewise_eq_of_mem _ _ _ hxΦ]
      obtain ⟨n, M, E, hM, hME⟩ := N.local_fault x hxp
      rw [hME, FunLike.coe_sum, Finset.sum_apply]
      exact Submodule.sum_mem _ fun i _ => fault_step_runC hxp hx hxΦ (M i) (hM i) (E i) ih'
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hxΦ]
      obtain ⟨A, hA⟩ := hB x hxp
      rw [hA]
      exact ideal_step_runC hxp hxΦ A ih'

/-- **Lemma 15.6 in operator form, with the bath split off**: for coherent noise whose ideal parts
act on the bath independently of the outcome, the fault-path operator `W_Φ` maps the initial
state into the span of the fault runs on `Φ` tensored with bath vectors. -/
theorem pathOp_mem_span_runC {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (hB : N.BathIndep) (Φ : Finset D.L) (h₀ : H) :
    N.pathOp Φ (initVec D.L D.Q h₀) ∈ runSpan (H := H) D Φ D.prog := by
  rw [QNoise.pathOp, evolS_apply]
  exact prod_mem_runSpan N hB Φ h₀ D.prog D.nodup fun _ h => h

end Paths

/-! ### Lemma 15.7 in Gram form and Theorem 15.5 -/

section Gram

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- **The good fault runs** of the level-`L` circuit: fault runs on fault paths whose level-`0`
image is empty. -/
def goodRuns (C : STower.Circuit Out) (L : ℕ) : Set (Cfg (towerS C L).L (towerS C L).Q → ℂ) :=
  {ξ | ∃ Φ, cbadS C L Φ = ∅ ∧ ∃ M ∈ Frames (towerS C L) Φ, ξ = runC (towerS C L).prog M}

/-- **Lemma 15.7 in Gram form** (the \*-decoder separates the ideal output from the junk,
bath-free): for any two good fault runs `ξ, ξ'` of the level-`L` circuit, the Gram form on the
outcome `o` is proportional to the ideal Born probability of `o`, `Gram_o(ξ, ξ') = c P_C(o)`. In
decoded coordinates `ξ = ψ_C ⊗ j` and `ξ' = ψ_C ⊗ j'`, and `c = ⟨j, j'⟩`. -/
def GramDecodes (C : STower.Circuit Out) (L : ℕ) : Prop :=
  ∀ ξ ∈ goodRuns C L, ∀ ξ' ∈ goodRuns C L, ∃ c : ℂ, ∀ o,
    gramQ (readQ (towerS C L)) ξ ξ' o = c * C.bornLaw 0 o

omit [DecidableEq Out] in
/-- The good part of the evolution is a superposition of good fault runs tensored with bath
vectors. -/
theorem goodOp_mem_span (C : STower.Circuit Out) (L : ℕ) {q : ℝ} (N : QNoise (towerS C L) H q)
    (hB : N.BathIndep) (h₀ : H) :
    goodOp C L N (initVec _ _ h₀) ∈
      Submodule.span ℂ {w | ∃ ξ ∈ goodRuns C L, ∃ h : H, w = tensV ξ h} := by
  rw [goodOp, FunLike.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun Φ hΦ => ?_
  refine Submodule.span_mono ?_ (pathOp_mem_span_runC N hB Φ h₀)
  rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
  exact ⟨_, ⟨Φ, (mem_filter.mp hΦ).2, M, hM, rfl⟩, h, rfl⟩

/-- **The Gram form of Lemma 15.7 gives its operator form**, for every bath and every coherent
noise whose ideal parts act on the bath independently of the outcome. -/
theorem decodesIdeal_of_gramDecodes (C : STower.Circuit Out) (L : ℕ) (hG : GramDecodes C L)
    {q : ℝ} (N : QNoise (towerS C L) H q) (hB : N.BathIndep) (h₀ : H) :
    DecodesIdeal C (towerS C L) (goodOp C L N (initVec _ _ h₀)) :=
  factor_of_gram _ hG (goodOp_mem_span C L N hB h₀)

/-- **Theorem 15.5 as a statistical distance, from the Gram form of Lemma 15.7.** For a Clifford
circuit `C` whose level-`L` tower satisfies `GramDecodes`, every isometric coherent noise below the
threshold whose ideal parts act on the bath independently of the outcome gives an outcome
distribution within statistical distance `ε (2 + 3 ε)` of the ideal one,
`ε = (1 + p_L) ^ T - 1`. -/
theorem statDist_tower_le_of_gramDecodes [Fintype Out] [Nontrivial H] (C : STower.Circuit Out)
    (L : ℕ) (hG : GramDecodes C L) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric)
    (hB : N.BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1)) :=
  statDist_tower_le_of_decodesIdeal C L hq₀ hsmall hth N hN h₀ hn₀
    (decodesIdeal_of_gramDecodes C L hG N hB h₀)

/-- **Theorem 15.5 as a statistical distance, the threshold, from the Gram form**: if the Gram
form of Lemma 15.7 holds at every level from some level on, then for every `ε > 0`, from some
level on, every simulation of `C` under isometric coherent noise of amplitude
`q₀ < 1 / 10484640` with outcome-independent ideal bath dynamics is within statistical distance
`ε` of the ideal outcome distribution. -/
theorem exists_level_statDist_le_of_gramDecodes [Fintype Out] [Nontrivial H]
    (C : STower.Circuit Out) {L₁ : ℕ} (hG : ∀ L ≥ L₁, GramDecodes C L) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → N.BathIndep →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ ε := by
  have hth : q₀ < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  set δ := min 1 (ε / 5) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀ hth
    (Fintype.card C.L) hδ0
  refine ⟨max L₀ L₁, fun L hL N hN hB h₀ hn₀ => ?_⟩
  refine (statDist_tower_le_of_gramDecodes C L (hG L (le_of_max_le_right hL)) hq₀
    (small_cohS hq₀ hlt.le) hth.le N hN hB h₀ hn₀).trans ?_
  set e := (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1
  have he : e < δ := hL₀ L (le_of_max_le_left hL)
  have he0 : 0 ≤ e := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L :=
      one_le_pow₀ (by linarith)
    simp only [e]
    linarith
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ ε / 5 := min_le_right _ _
  nlinarith

end Gram

/-! ### The Gram form at level `0` and for deterministic answers -/

section Instances

variable {Out : Type} [DecidableEq Out]

omit [DecidableEq Out] in
theorem regRec_eq_qrec_zero (D : STower.Circuit Out) (P : List (D.L × Op D.Q)) (s : D.L → Bool) :
    regRec P s = qrec D.basis 0 P s :=
  foldl_congr_mem (fun x _ r => by
    simp only [Pi.zero_apply, flipOf_zero, bool_add_false]) 0

omit [DecidableEq Out] in
/-- **The ideal run is the ideal Kraus column**: after the prefix `P` the ideal fault run has the
amplitude `K_{0, s} |0…0⟩` at the register `s` (clear outside `P`). -/
theorem runC_idealM_apply (D : STower.Circuit Out) :
    ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      ∀ p : Cfg D.L D.Q, runC P (idealM D) p =
        if ∀ l, l ∉ P.map Prod.fst → p.1 l = false then
          kcol D.basis D.had D.ph D.dg 0 P p.1 p.2 else 0 := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _ p
    obtain ⟨s, u⟩ := p
    simp only [runC, List.foldl_nil, cfg0, List.map_nil, List.not_mem_nil, not_false_eq_true,
      forall_const, kcol, skprod, Matrix.one_apply]
    by_cases hs : s = 0
    · subst hs
      by_cases hu : u = 0
      · simp [hu]
      · simp [hu]
    · have : ¬ ∀ l, s l = false := fun h => hs (funext h)
      simp [hs, this]
  | append_singleton P x ih =>
    intro hnd hsub p
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    have hxp : x ∈ D.prog := hsub x (List.mem_append_right _ (List.mem_singleton_self _))
    have ih' := ih hnd' fun y hy => hsub y (List.mem_append_left _ hy)
    obtain ⟨s, u⟩ := p
    rw [runC_snoc, slotC, idealM_eq D hxp]
    simp only [ih']
    have hcond : (∀ l, l ∉ P.map Prod.fst → Function.update s x.1 false l = false) ↔
        ∀ l, l ∉ (P ++ [x]).map Prod.fst → s l = false := by
      constructor
      · intro h l hl
        have hne : l ≠ x.1 := fun e => hl (by simp [e])
        have := h l (fun h' => hl (by simp [h']))
        rwa [Function.update_of_ne hne] at this
      · intro h l hl
        by_cases e : l = x.1
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact h l (by simp [hl, e])
    by_cases hc : ∀ l, l ∉ (P ++ [x]).map Prod.fst → s l = false
    · rw [ite_eq_left hc]
      have hc' := hcond.mpr hc
      simp only [ite_eq_left hc']
      have hk := kcol_snoc D.basis D.had D.ph D.dg (0 : D.L → Fault) x hx s 0 (s x.1)
      have h0 : Function.update (0 : D.L → Fault) x.1 0 = 0 := by
        rw [Function.update_eq_iff]
        exact ⟨rfl, fun _ _ => rfl⟩
      rw [h0, Function.update_eq_self] at hk
      have hk' : kcol D.basis D.had D.ph D.dg 0 P (Function.update s x.1 false) =
          kcol D.basis D.had D.ph D.dg 0 P s := by
        unfold kcol
        rw [skprod_update _ _ _ _ _ hx]
      rw [hk, hk']
      rfl
    · rw [ite_eq_right hc]
      have hc' : ¬ ∀ l, l ∉ P.map Prod.fst → Function.update s x.1 false l = false :=
        fun h => hc (hcond.mp h)
      simp only [ite_eq_right hc', mul_zero, sum_const_zero]

/-- **The Born rule for the ideal run**: the ideal fault run of a Clifford circuit has the ideal
Born-rule outcome distribution, `Gram_o(ξ₀, ξ₀) = P_C(o)`. -/
theorem gramQ_ideal (D : STower.Circuit Out) (o : Out) :
    gramQ (readQ D) (runC D.prog (idealM D)) (runC D.prog (idealM D)) o = D.bornLaw 0 o := by
  have hrun : ∀ p : Cfg D.L D.Q, runC D.prog (idealM D) p =
      kcol D.basis D.had D.ph D.dg 0 D.prog p.1 p.2 := fun p => by
    rw [runC_idealM_apply D D.prog D.nodup (fun _ h => h) p,
      ite_eq_left fun l hl => absurd (D.complete l) hl]
  have hB : D.bornLaw 0 o =
      ∑ s, if D.readout (regRec D.prog s) = o then D.branchProb 0 s else 0 := by
    rw [STower.Circuit.bornLaw_eq]
    unfold STower.Circuit.recDist
    have e : ∀ r : D.L → Bool, (if D.readout r = o then
        ∑ m, (if D.qrecord 0 m = r then D.branchProb 0 m else 0) else 0) =
        ∑ m, if D.qrecord 0 m = r then (if D.readout r = o then D.branchProb 0 m else 0)
          else 0 := by
      intro r
      split_ifs with h
      · rfl
      · simp
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    rw [regRec_eq_qrec_zero]
    rfl
  rw [hB]
  unfold gramQ
  simp only [hrun]
  rw [sum_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  change (∑ u, if D.readout (regRec D.prog s) = o then _ else _) = _
  by_cases h : D.readout (regRec D.prog s) = o
  · simp only [ite_eq_left h]
    rw [STower.Circuit.branchProb]
    push_cast
    refine sum_congr rfl fun u _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  · simp only [ite_eq_right h, sum_const_zero, Complex.ofReal_zero]

/-- **The Gram form of Lemma 15.7 at level `0`**, for every Clifford circuit (random outcomes
included): at level `0` a good fault path is empty, every good run is the ideal run, and its
Gram form is the ideal Born distribution (`c = 1`). -/
theorem gramDecodes_zero (C : STower.Circuit Out) : GramDecodes C 0 := by
  have key : ∀ ξ ∈ goodRuns C 0, ξ = runC C.prog (idealM C) := by
    rintro ξ ⟨Φ, hΦ, M, hM, rfl⟩
    change Φ = ∅ at hΦ
    subst hΦ
    exact runC_congr fun x hx => ((hM x hx).1 (notMem_empty _)).trans (idealM_eq C hx).symm
  intro ξ hξ ξ' hξ'
  refine ⟨1, fun o => ?_⟩
  rw [key ξ hξ, key ξ' hξ', one_mul]
  exact gramQ_ideal C o

omit [DecidableEq Out] in
/-- A fault run is a superposition of Pauli-fault branches: a nonzero amplitude comes from a
branch with Pauli faults on the fault path only, of positive Born probability. -/
theorem exists_branch_of_runC_ne_zero [DecidableEq Out] (D : STower.Circuit Out)
    {Φ : Finset D.L} {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    {p : Cfg D.L D.Q} (hp : runC D.prog M p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l ∉ Φ, F l = 0) ∧ 0 < D.bornLaw F (readQ D p) := by
  have hmem := mem_span_gens_prod (H := ℂ) (β := D.basis) (had := D.had) (ph := D.ph)
    (dg := D.dg) (φ₀ := fun u => if u = 0 then 1 else 0)
    Φ (1 : ℂ) D.prog D.nodup
    (fun l => slotOp l (M l) (fun _ => ContinuousLinearMap.id ℂ ℂ)) fun x hx =>
      ⟨fun h => ⟨fun _ => ContinuousLinearMap.id ℂ ℂ, by
        rw [(hM x hx).1 h]
        rfl⟩,
       fun h => ⟨1, fun _ => M x.1, fun _ _ => ContinuousLinearMap.id ℂ ℂ,
        fun _ b => (hM x hx).2 h b, by rw [Fin.sum_univ_one]⟩⟩
  have e := prod_slotOp_tensV (H := ℂ) M 1 D.prog
  rw [← initVec_eq_tensV] at e
  rw [show vec 0 (fun u => if u = 0 then 1 else 0) (1 : ℂ) = initVec D.L D.Q (1 : ℂ) from rfl,
    e] at hmem
  have hp' : tensV (runC D.prog M) (1 : ℂ) p ≠ 0 := by
    rw [tensV_apply, smul_eq_mul, mul_one]
    exact hp
  obtain ⟨F, m, hF, hrec, hu⟩ := exists_branch_of_mem_span hmem p hp'
  rw [kvec_zero] at hu
  refine ⟨F, hF, ?_⟩
  have h := bornLaw_pos_of_kcol_ne_zero D F m hu
  rwa [show D.qrecord F m = regRec D.prog p.1 from hrec] at h

/-- **Lemma 14.5 for fault runs**: a good fault run of the level-`L` circuit has no component on
the registers whose decoded outcome the ideal circuit never produces. -/
theorem bornLaw_pos_of_runC_ne_zero (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) {ξ : Cfg (towerS C L).L (towerS C L).Q → ℂ} (hξ : ξ ∈ goodRuns C L)
    (p : Cfg (towerS C L).L (towerS C L).Q) (hp : ξ p ≠ 0) :
    0 < C.bornLaw 0 (readQ (towerS C L) p) := by
  obtain ⟨Φ, hΦ, M, hM, rfl⟩ := hξ
  obtain ⟨F, hF, h⟩ := exists_branch_of_runC_ne_zero (towerS C L) hM hp
  rwa [bornLaw_eq_of_cbadS_eq_empty C hC L Φ F hF hΦ] at h

/-- **The Gram form of Lemma 15.7 for a deterministic answer**, at every level: the good runs
live on registers decoding to the ideal outcome `o`, so their Gram form vanishes elsewhere. -/
theorem gramDecodes_of_det [Finite Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {o : Out}
    (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) : GramDecodes C L := by
  intro ξ hξ ξ' hξ'
  refine ⟨gramQ (readQ (towerS C L)) ξ ξ' o, fun o' => ?_⟩
  rw [bornLaw_eq_point C hdet]
  unfold PauliFrame.pointDistOn
  split_ifs with h
  · rw [h, Complex.ofReal_one, mul_one]
  · rw [Complex.ofReal_zero, mul_zero]
    refine sum_eq_zero fun p hp => ?_
    have hr : readQ (towerS C L) p = o' := (mem_filter.mp hp).2
    by_cases h0 : ξ p = 0
    · rw [h0, star_zero, zero_mul]
    · have := bornLaw_pos_of_runC_ne_zero C hC L hξ p h0
      rw [hr, hdet o' h] at this
      exact absurd this (lt_irrefl _)

end Instances

end QCoh
