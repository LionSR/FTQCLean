/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertShorEC
import FTQCLean.FT.HierarchyTeleportation
import FTQCLean.FT.Gadget.BranchwiseEC
import FTQCLean.ForMathlib.Fintype.SumArrow

/-!
# The Shor EC circuit as a gadget: trace preservation, (EC-A) and (EC-B)

`FTQCLean.FT.HilbertShorEC` proves Theorem 12.3 for the Shor EC circuit branchwise: every Kraus
operator of the noisy circuit, for one record of the cat readouts and one choice of Kraus
operators at the locations, satisfies the Hilbert ECRP and ECCP (`Gadget.IsFTECH`). The
conditions (EC-A) and (EC-B) of Trivedi's notes (NAT3045 (2026), Part 3, §2.2; `FT.IsFTEC`) are
conditions on the channel of the gadget, whose Kraus operators range over all records. This file
packages the circuit as such a gadget and proves the channel conditions.

* **Trace preservation.** `IsTPGadget G` says that for trace-preserving CP faults supported on
  their locations, the Kraus operators of the circuits `G r` over all records `r` form a
  trace-preserving family. It holds for one step of a cat-state measurement when the cat
  preparation is trace preserving (`isTPGadget_step`, `IsTPPrep`): the controlled layer is
  unitary (`CtrlLayer.conjTranspose_mat_mul`), the transversal `X` readout is a complete
  measurement (`sum_conjTranspose_contractX`) and attaching the ancilla scales by its norm
  (`conjTranspose_embedX_mul`); for the correction (`isTPGadget_corr`); and it is preserved by
  composition with records (`IsTPGadget.then`, `isTPGadget_seq`). Hence the Shor EC circuit is
  trace preserving over all records (`isTPGadget_shor`).
* **The gadget.** `shorGadget` has, with `σ ()` faults, the Kraus families of the noisy Shor EC
  circuit for fault paths of `σ ()` locations carrying trace-preserving CP maps, indexed by the
  records of all cat readouts and a Kraus operator per location.
* **(EC-A) and (EC-B).** `shorGadget_isFTEC` combines the branchwise theorem with trace
  preservation through `FT.isFTEC_of_isFTECH`. `exists_shorGadget_isFTEC` is the unconditional
  form for every stabilizer code, with the normalized cat state `normCat` (the cat state of
  `exists_shorCircuit_hilbert_isFTECH` is unnormalized, which keeps it from being trace
  preserving; the branchwise conditions do not see the normalization, `realizesPrep_of_smul`).

## Main statements

* `PauliFrame.AncCircuit.isTPGadget_shor`: trace preservation of the Shor EC circuit.
* `PauliFrame.AncCircuit.shorGadget_tp`, `PauliFrame.AncCircuit.shorGadget_isFTEC`,
  `PauliFrame.AncCircuit.exists_shorGadget_isFTEC`: the Shor EC gadget is trace preserving and
  satisfies (EC-A) and (EC-B).

Sources: Trivedi, NAT3045 (2026), Part 3, §2.2; D. Gottesman, *Surviving as a Quantum Computer
in a Classical World* (draft of 31 March 2026), Sections 12.2.1–12.2.2, Theorem 12.3,
Definitions 10.17–10.18.
-/

open Finset Matrix

namespace PauliFrame

namespace AncCircuit

open ECCircuit

/-! ### Trace-preserving families -/

section Generic

variable {X Y Z I J : Type*} [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

/-- Following a family by a trace-preserving family keeps the total `∑ f† f`. -/
theorem sum_conj_mul_of_tp (f : I → Matrix Y X ℂ) (g : I → J → Matrix Z Y ℂ) [DecidableEq Y]
    (hg : ∀ i, ∑ j, (g i j)ᴴ * g i j = 1) :
    ∑ i, ∑ j, (g i j * f i)ᴴ * (g i j * f i) = ∑ i, (f i)ᴴ * f i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j, (g i j * f i)ᴴ * (g i j * f i) = (f i)ᴴ * (∑ j, (g i j)ᴴ * g i j) * f i := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (f i)ᴴ * f i := by rw [hg i, Matrix.mul_one]

/-- **Products of trace-preserving families.** The ordered product of one Kraus operator of a
trace-preserving family at each position is a trace-preserving family. -/
theorem sum_conj_listProd_ofFn {n' : Type*} [Fintype n'] [DecidableEq n'] :
    ∀ (n : ℕ) (B : Fin n → Type*) [∀ k, Fintype (B k)] (K : ∀ k, B k → Matrix n' n' ℂ),
      (∀ k, ∑ b, (K k b)ᴴ * K k b = 1) →
      ∑ b : (∀ k, B k), ((List.ofFn fun k => K k (b k)).prod)ᴴ *
        (List.ofFn fun k => K k (b k)).prod = 1
  | 0, B, _, K, _ => by simp
  | n + 1, B, _, K, hK => by
    rw [← (Fin.consEquiv B).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons]
    rw [sum_conj_mul_of_tp (fun y : (∀ i, B i.succ) => (List.ofFn fun k => K k.succ (y k)).prod)
      (fun _ x => K 0 x) (fun _ => hK 0)]
    exact sum_conj_listProd_ofFn n (fun i => B i.succ) (fun k => K k.succ) fun k => hK k.succ

/-- **A layer of trace-preserving faults is trace preserving.** -/
theorem sum_conj_prodML {L n' : Type*} [Fintype L] [DecidableEq L] [Fintype n'] [DecidableEq n']
    (A : L → Type*) [∀ l, Fintype (A l)] (K : ∀ l, A l → Matrix n' n' ℂ)
    (hK : ∀ l, ∑ a, (K l a)ᴴ * K l a = 1) :
    ∑ a : (∀ l, A l), (prodML L _ fun l => K l (a l))ᴴ * (prodML L _ fun l => K l (a l)) = 1 := by
  simp only [prodML_apply]
  rw [← (Equiv.piCongrLeft' A (Fintype.equivFin L)).symm.sum_comp]
  have he : ∀ (b : ∀ k, A ((Fintype.equivFin L).symm k)) k,
      (Equiv.piCongrLeft' A (Fintype.equivFin L)).symm b ((Fintype.equivFin L).symm k) = b k :=
    fun b k => Equiv.piCongrLeft'_symm_apply_apply A _ b k
  simp only [he]
  set e := Fintype.equivFin L
  exact sum_conj_listProd_ofFn _ (fun k => A (e.symm k)) (fun k => K (e.symm k))
    fun k => hK _

end Generic

/-! ### Restriction of trace-preserving faults to a sub-register -/

section Restrict

variable {Q Q₁ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁]
  {e : Q₁ → Q}

omit [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] in
theorem extendZero_apply (he : Function.Injective e) (u : Q₁ → F2) (a : Q₁) :
    extendZero e u (e a) = u a := by
  simp [extendZero, he.extend_apply]

omit [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] in
theorem extendZero_injective (he : Function.Injective e) :
    Function.Injective (extendZero e) := fun u v h => funext fun a => by
  rw [← extendZero_apply he u a, ← extendZero_apply he v a, h]

omit [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] in
theorem extendZero_apply_of_notMem (u : Q₁ → F2) {q : Q} (hq : q ∉ Set.range e) :
    extendZero e u q = 0 := by
  simp [extendZero, Function.extend_apply' _ _ _ (by simpa using hq)]

/-- **Restriction is multiplicative on operators supported on the sub-register.** -/
theorem restrictLin_mul (he : Function.Injective e) {D : Finset Q}
    (hD : ∀ q ∈ D, q ∈ Set.range e) {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : ManyBody.IsSupportedOn M D) (N : Matrix (Q → F2) (Q → F2) ℂ) :
    restrictLin e (M * N) = restrictLin e M * restrictLin e N := by
  ext u v
  simp only [restrictLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (extendZero e) (extendZero_injective he) _ _
    (fun w hw => ?_) fun w => rfl).symm
  have hq : ∃ q ∉ Set.range e, w q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hw ⟨fun a => w (e a), funext fun q => ?_⟩
    by_cases hqe : q ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hqe
      exact extendZero_apply he _ a
    · rw [extendZero_apply_of_notMem _ hqe, hcon q hqe]
  obtain ⟨q, hqe, hwq⟩ := hq
  rw [hM.1 _ _ ⟨q, fun h => hqe (hD q h), by
    rw [extendZero_apply_of_notMem _ hqe]; exact fun h => hwq h.symm⟩, zero_mul]

omit [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] in
theorem restrictLin_conjTranspose (M : Matrix (Q → F2) (Q → F2) ℂ) :
    restrictLin e Mᴴ = (restrictLin e M)ᴴ := by
  ext u v
  simp [restrictLin]

omit [DecidableEq Q] [DecidableEq Q₁] in
theorem restrictLin_one (he : Function.Injective e) :
    restrictLin e (1 : Matrix (Q → F2) (Q → F2) ℂ) = 1 := by
  ext u v
  simp only [restrictLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply,
    (extendZero_injective he).eq_iff]

/-- **The restriction of a trace-preserving family supported on the sub-register is trace
preserving.** -/
theorem sum_conj_restrictLin (he : Function.Injective e) {D : Finset Q}
    (hD : ∀ q ∈ D, q ∈ Set.range e) {A : Type*} [Fintype A]
    (K : A → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1)
    (hsupp : ∀ a, ManyBody.IsSupportedOn (K a) D) :
    ∑ a, (restrictLin e (K a))ᴴ * restrictLin e (K a) = 1 := by
  simp only [← restrictLin_conjTranspose,
    ← restrictLin_mul he hD (Matrix.IsSupportedOn.conjTranspose (hsupp _)),
    ← map_sum, hK, restrictLin_one he]

omit [Fintype Q] [Fintype Q₁] [DecidableEq Q₁] in
/-- **The restriction of an operator supported on the image of a set is supported on the set.** -/
theorem restrictLin_isSupportedOn (he : Function.Injective e) {D : Finset Q₁}
    {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : ManyBody.IsSupportedOn M (D.image e)) :
    ManyBody.IsSupportedOn (restrictLin e M) D := by
  have hext : ∀ (σ τ : Q₁ → F2) (q : Q), q ∉ D.image e → (∀ v ∉ D, σ v = τ v) →
      extendZero e σ q = extendZero e τ q := fun σ τ q hq h => by
    by_cases hqe : q ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hqe
      rw [extendZero_apply he, extendZero_apply he]
      exact h v fun hv => hq (Finset.mem_image_of_mem e hv)
    · rw [extendZero_apply_of_notMem _ hqe, extendZero_apply_of_notMem _ hqe]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => hM.1 _ _ ⟨e v, fun h => hv ?_, ?_⟩, fun σ τ σ' τ' h1 h2 h3 h4 =>
    hM.2 _ _ _ _ ?_ ?_ (fun q hq => hext σ τ q hq h3) fun q hq => hext σ' τ' q hq h4⟩
  · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h
    exact he hwv ▸ hw
  · change extendZero e σ (e v) ≠ extendZero e τ (e v)
    rwa [extendZero_apply he, extendZero_apply he]
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
    change extendZero e σ (e w) = extendZero e σ' (e w)
    rw [extendZero_apply he, extendZero_apply he]
    exact h1 w hw
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
    change extendZero e τ (e w) = extendZero e τ' (e w)
    rw [extendZero_apply he, extendZero_apply he]
    exact h2 w hw

end Restrict

/-! ### Trace preservation of circuits with records -/

section Circuits

universe u

/-- Decidable equality of the locations of `n` circuits in a row. -/
@[instance_reducible] def SeqLoc.decEq (L : Type u) [DecidableEq L] :
    (n : ℕ) → DecidableEq (SeqLoc L n)
  | 0 => fun a => (show PEmpty from a).elim
  | n + 1 => @instDecidableEqSum _ _ (SeqLoc.decEq L n) _

instance (L : Type u) [DecidableEq L] (n : ℕ) : DecidableEq (SeqLoc L n) := SeqLoc.decEq L n

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]

/-- **A trace-preserving circuit with records.** For every choice of trace-preserving CP maps at
the locations, given by Kraus operators supported on the qubits of the locations, the Kraus
operators of the circuit, over all its records `r` and all choices `a` of a Kraus operator per
location, form a trace-preserving family. -/
def IsTPGadget {T L : Type*} [Fintype T] [Fintype L] [DecidableEq L]
    (G : T → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ)) : Prop :=
  ∀ (A : L → Type) [∀ l, Fintype (A l)] (K : ∀ l, A l → Matrix (Q → F2) (Q → F2) ℂ),
    (∀ l, ∑ a, (K l a)ᴴ * K l a = 1) →
    (∀ r l a, ManyBody.IsSupportedOn (K l a) ((G r).supp l)) →
    ∑ r, ∑ a : (∀ l, A l), ((G r).krausOp K a)ᴴ * (G r).krausOp K a = 1

theorem sum_conj_mul_of_tp₂ {X Y Z I J₁ J₂ : Type*} [Fintype Y] [Fintype Z] [Fintype I]
    [Fintype J₁] [Fintype J₂] [DecidableEq Y] (f : I → Matrix Y X ℂ)
    (g : I → J₁ → J₂ → Matrix Z Y ℂ) (hg : ∀ i, ∑ j₁, ∑ j₂, (g i j₁ j₂)ᴴ * g i j₁ j₂ = 1) :
    ∑ i, ∑ j₁, ∑ j₂, (g i j₁ j₂ * f i)ᴴ * (g i j₁ j₂ * f i) = ∑ i, (f i)ᴴ * f i := by
  have h := sum_conj_mul_of_tp f (fun i (p : J₁ × J₂) => g i p.1 p.2) fun i => by
    rw [Fintype.sum_prod_type]; exact hg i
  simpa only [Fintype.sum_prod_type] using h

/-- The Kraus operators of a circuit after another split into those of the two parts. -/
theorem sum_krausOp_then {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
    [DecidableEq L₂] (A : LocGadget Q L₁ (Matrix (ι → F2) (ι → F2) ℂ))
    (B : LocGadget Q L₂ (Matrix (ι → F2) (ι → F2) ℂ)) (Aty : L₁ ⊕ L₂ → Type)
    [∀ l, Fintype (Aty l)] (K : ∀ l, Aty l → Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ a : (∀ l, Aty l), ((thenGadget A B).krausOp K a)ᴴ * (thenGadget A B).krausOp K a =
      ∑ a₁ : (∀ l, Aty (Sum.inl l)), ∑ a₂ : (∀ l, Aty (Sum.inr l)),
        (B.krausOp (fun l => K (Sum.inr l)) a₂ * A.krausOp (fun l => K (Sum.inl l)) a₁)ᴴ *
          (B.krausOp (fun l => K (Sum.inr l)) a₂ * A.krausOp (fun l => K (Sum.inl l)) a₁) := by
  rw [← (Equiv.sumPiEquivProdPi Aty).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Trace preservation of one circuit after another**, the second chosen from the records of
the first. -/
theorem IsTPGadget.then {T₁ T₂ L₁ L₂ : Type*} [Fintype T₁] [Fintype T₂] [Nonempty T₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    {A : T₁ → LocGadget Q L₁ (Matrix (ι → F2) (ι → F2) ℂ)}
    {B : T₁ → T₂ → LocGadget Q L₂ (Matrix (ι → F2) (ι → F2) ℂ)} (hA : IsTPGadget A)
    (hB : ∀ r, IsTPGadget (B r)) :
    IsTPGadget fun p : T₁ × T₂ => thenGadget (A p.1) (B p.1 p.2) := by
  intro Aty _ K hK hS
  rw [Fintype.sum_prod_type]
  simp only [sum_krausOp_then]
  have h1 : ∀ r₁, ∑ r₂ : T₂, ∑ a₁ : (∀ l, Aty (Sum.inl l)), ∑ a₂ : (∀ l, Aty (Sum.inr l)),
      ((B r₁ r₂).krausOp (fun l => K (Sum.inr l)) a₂ *
        (A r₁).krausOp (fun l => K (Sum.inl l)) a₁)ᴴ *
      ((B r₁ r₂).krausOp (fun l => K (Sum.inr l)) a₂ *
        (A r₁).krausOp (fun l => K (Sum.inl l)) a₁) =
      ∑ a₁ : (∀ l, Aty (Sum.inl l)), ((A r₁).krausOp (fun l => K (Sum.inl l)) a₁)ᴴ *
        (A r₁).krausOp (fun l => K (Sum.inl l)) a₁ := fun r₁ => by
    rw [Finset.sum_comm]
    exact sum_conj_mul_of_tp₂ _ (fun _ r₂ a₂ => (B r₁ r₂).krausOp (fun l => K (Sum.inr l)) a₂)
      fun _ => hB r₁ (fun l => Aty (Sum.inr l)) (fun l => K (Sum.inr l)) (fun l => hK _)
        fun r₂ l a => hS (r₁, r₂) (Sum.inr l) a
  simp only [h1]
  exact hA (fun l => Aty (Sum.inl l)) (fun l => K (Sum.inl l)) (fun l => hK _)
    fun r₁ l a => hS (r₁, Classical.arbitrary T₂) (Sum.inl l) a

/-- A record of `n` circuits in a row, extended by a default value after the `n`-th. -/
def extRec {T : Type*} [Inhabited T] {n : ℕ} (ρ : Fin n → T) (i : ℕ) : T :=
  if h : i < n then ρ ⟨i, h⟩ else default

theorem extRec_snoc_of_lt {T : Type*} [Inhabited T] {n : ℕ} (ρ : Fin n → T) (x : T) {i : ℕ}
    (hi : i < n) : extRec (Fin.snoc ρ x : Fin (n + 1) → T) i = extRec ρ i := by
  have h1 : i < n + 1 := by omega
  simp only [extRec, h1, hi, ↓reduceDIte]
  exact Fin.snoc_castSucc (α := fun _ => T) x ρ ⟨i, hi⟩

theorem extRec_snoc_self {T : Type*} [Inhabited T] {n : ℕ} (ρ : Fin n → T) (x : T) :
    extRec (Fin.snoc ρ x : Fin (n + 1) → T) n = x := by
  simp only [extRec, Nat.lt_add_one, ↓reduceDIte]
  exact Fin.snoc_last (α := fun _ => T) x ρ

/-- `n` circuits in a row only depend on the first `n` circuits. -/
theorem seqGadget_congr {L : Type*} {G G' : ℕ → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ)} :
    ∀ {n : ℕ}, (∀ i < n, G i = G' i) → seqGadget G n = seqGadget G' n
  | 0, _ => rfl
  | n + 1, h => by
    change thenGadget (seqGadget G n) (G n) = thenGadget (seqGadget G' n) (G' n)
    rw [seqGadget_congr fun i hi => h i (by omega), h n (by omega)]

/-- **Trace preservation of circuits in a row**, each with its own records. -/
theorem isTPGadget_seq {T L : Type*} [Fintype T] [Inhabited T] [Fintype L] [DecidableEq L]
    (G : ℕ → T → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ)) (hG : ∀ i, IsTPGadget (G i)) :
    ∀ n, IsTPGadget fun ρ : Fin n → T => seqGadget (fun i => G i (extRec ρ i)) n
  | 0 => by
    intro A _ K _ _
    simp [LocGadget.krausOp, seqGadget]
  | n + 1 => by
    intro A instA K hK hS
    have key : ∀ p : (Fin n → T) × T,
        seqGadget (fun i => G i (extRec (Fin.snoc p.1 p.2 : Fin (n + 1) → T) i)) (n + 1) =
          thenGadget (seqGadget (fun i => G i (extRec p.1 i)) n) (G n p.2) := fun p => by
      change thenGadget _ (G n (extRec (Fin.snoc p.1 p.2 : Fin (n + 1) → T) n)) = _
      rw [seqGadget_congr fun i hi => by rw [extRec_snoc_of_lt _ _ hi], extRec_snoc_self]
    let _ : ∀ l : SeqLoc L n ⊕ L, Fintype (A l) := instA
    have hthen := IsTPGadget.then (isTPGadget_seq G hG n) (fun (_ : Fin n → T) => hG n) A K hK
      fun p l a => by simpa only [key p] using hS (Fin.snoc p.1 p.2) l a
    rw [Fintype.sum_prod_type] at hthen
    rw [← (Fin.snocEquiv fun _ => T).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun ρ' _ => Finset.sum_congr rfl fun x _ => ?_) hthen
    rw [Fin.snocEquiv_apply]
    dsimp only
    rw [key (ρ', x)]
    rfl

end Circuits

/-! ### The pieces of one step -/

section StepPieces

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumElim_eq_sumElim_iff {d d' : ι → F2} {c c' : κ → F2} :
    (Sum.elim d c : ι ⊕ κ → F2) = Sum.elim d' c' ↔ d = d' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun k => congrFun h (Sum.inr k)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem contractX_apply (r : κ → F2) (d : ι → F2) (t : ι ⊕ κ → F2) :
    contractX r d t =
      if d = (fun i => t (Sum.inl i)) then hadRow r (fun k => t (Sum.inr k)) else 0 := by
  have h := contractX_mulVec r (Pi.single t 1) d
  rw [Matrix.mulVec_single_one] at h
  rw [show contractX r d t = (contractX r).col t d from rfl, h]
  conv_lhs => rw [eq_sumElim t]
  simp only [Pi.single_apply, sumElim_eq_sumElim_iff, mul_ite, mul_one, mul_zero]
  by_cases hd : d = fun i => t (Sum.inl i)
  · simp [hd]
  · simp [hd]

theorem star_hadRow_mul_hadRow_sum (c c' : κ → F2) :
    ∑ r, star (hadRow r c) * hadRow r c' = if c = c' then 1 else 0 := by
  have hs : ∀ v : F2, star (sgn v) = sgn v := fun v => by
    rw [sgn, Pauli.phaseChar_toPhase]
    simp
  have hsq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ) *
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ = ((2 : ℂ) ^ Fintype.card κ)⁻¹ := by
    rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), inv_pow]
    norm_num
  have h1 : ∀ r, star (hadRow r c) * hadRow r c' =
      ((2 : ℂ) ^ Fintype.card κ)⁻¹ * (-1 : ℂ) ^ (r ⬝ᵥ (c + c')).val := fun r => by
    rw [hadRow, hadRow, star_mul', hs, mul_mul_mul_comm, hsq, ← sgn_add, ← dotProduct_add, sgn,
      Pauli.phaseChar_toPhase]
  simp only [h1, ← Finset.mul_sum, F2.sum_neg_one_pow_dotProduct (R := ℂ)]
  have hab : ∀ a b : F2, a + b = 0 ↔ a = b := by decide
  have hcc : c + c' = 0 ↔ c = c' := by
    constructor
    · intro h
      funext k
      exact (hab _ _).1 (congrFun h k)
    · rintro rfl
      funext k
      exact (hab _ _).2 rfl
  by_cases h : c = c'
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcc.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact inv_mul_cancel₀ (pow_ne_zero _ (two_ne_zero (α := ℂ)))
  · simp only [show ¬ c + c' = 0 from fun h' => h (hcc.1 h'), h, ↓reduceIte, mul_zero]

/-- **The transversal `X` readout of the ancilla is a complete measurement.** -/
theorem sum_conjTranspose_contractX :
    ∑ r : κ → F2, (contractX (ι := ι) r)ᴴ * contractX r = 1 := by
  ext t t'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, contractX_apply,
    apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single (fun i => t (Sum.inl i))
    (fun d _ hd => by simp [hd]) (by simp)]
  simp only [↓reduceIte]
  have ht : t = t' ↔ (fun i => t (Sum.inl i)) = (fun i => t' (Sum.inl i)) ∧
      (fun k => t (Sum.inr k)) = (fun k => t' (Sum.inr k)) := by
    conv_lhs => rw [eq_sumElim t, eq_sumElim t']
    exact sumElim_eq_sumElim_iff
  by_cases h : (fun i => t (Sum.inl i)) = fun i => t' (Sum.inl i)
  · simp only [h, ↓reduceIte, Matrix.one_apply, ht, true_and]
    exact star_hadRow_mul_hadRow_sum _ _
  · simp only [h, ↓reduceIte, Matrix.one_apply, ht, false_and]

theorem CtrlLayer.mat_apply (L : CtrlLayer ι κ) (d c d' c') :
    L.mat (Sum.elim d c) (Sum.elim d' c') =
      if c = c' then Pauli.toMatrix (L.word c) d d' else 0 := by
  have h := L.mat_mulVec_sumElim (Pi.single (Sum.elim d' c') 1) d c
  rw [Matrix.mulVec_single_one] at h
  rw [show L.mat (Sum.elim d c) (Sum.elim d' c') = L.mat.col (Sum.elim d' c') (Sum.elim d c)
    from rfl, h]
  have hg : (fun d'' => (Pi.single (Sum.elim d' c') (1 : ℂ) : (ι ⊕ κ → F2) → ℂ)
      (Sum.elim d'' c)) = if c = c' then Pi.single d' 1 else 0 := by
    funext d''
    by_cases hc : c = c'
    · simp [Pi.single_apply, sumElim_eq_sumElim_iff, hc]
    · simp [sumElim_eq_sumElim_iff, hc]
  rw [hg]
  by_cases hc : c = c'
  · simp only [hc, ↓reduceIte, Matrix.mulVec_single_one]
    rfl
  · simp only [hc, ↓reduceIte, Matrix.mulVec_zero, Pi.zero_apply]

/-- **The controlled layer is unitary.** -/
theorem CtrlLayer.conjTranspose_mat_mul (L : CtrlLayer ι κ) : (L.mat)ᴴ * L.mat = 1 := by
  ext t t'
  rw [eq_sumElim t, eq_sumElim t']
  generalize (fun i => t (Sum.inl i)) = d
  generalize (fun k => t (Sum.inr k)) = c
  generalize (fun i => t' (Sum.inl i)) = d'
  generalize (fun k => t' (Sum.inr k)) = c'
  rw [Matrix.mul_apply, Fintype.sum_sumArrow, Finset.sum_comm]
  simp only [conjTranspose_apply, CtrlLayer.mat_apply, apply_ite (star : ℂ → ℂ), star_zero,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply, sumElim_eq_sumElim_iff]
  by_cases hc : c' = c
  · subst hc
    have hu := Matrix.mem_unitaryGroup_iff'.1 (Pauli.toMatrix_mem_unitaryGroup (L.word c'))
    rw [Matrix.star_eq_conjTranspose] at hu
    have := congrFun (congrFun hu d) d'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [and_true, ↓reduceIte, conjTranspose_apply] using this
  · simp only [hc, Ne.symm hc, and_false, ↓reduceIte]

omit [Fintype κ] [DecidableEq κ] in
theorem embedX_sumElim (ζ : (κ → F2) → ℂ) (x d : ι → F2) (b : κ → F2) :
    attach (Equiv.refl (ι ⊕ κ)) ζ (Sum.elim x b) d = if x = d then ζ b else 0 :=
  rfl

/-- **Attaching the ancilla multiplies the norm by that of the ancilla state.** -/
theorem conjTranspose_embedX_mul (ζ : (κ → F2) → ℂ) :
    (attach (Equiv.refl (ι ⊕ κ)) ζ)ᴴ * attach (Equiv.refl (ι ⊕ κ)) ζ =
      (star ζ ⬝ᵥ ζ) • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  ext d d'
  have key : ∀ x b,
      star (attach (Equiv.refl (ι ⊕ κ)) ζ (Sum.elim x b) d) *
        attach (Equiv.refl (ι ⊕ κ)) ζ (Sum.elim x b) d' =
      if x = d then (if x = d' then star (ζ b) * ζ b else 0) else 0 := fun x b => by
    rw [embedX_sumElim, embedX_sumElim]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Fintype.sum_sumArrow]
  simp only [conjTranspose_apply, key, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, dotProduct, Pi.star_apply]
  split_ifs <;> simp

end StepPieces

/-! ### Trace preservation of one step -/

section StepTP

variable {ι κ Lc : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lc] [DecidableEq Lc]

/-- **A trace-preserving preparation circuit**: for trace-preserving CP maps at its locations
(supported on their qubits) the prepared states, over all choices of Kraus operators, have total
squared norm one. -/
def IsTPPrep (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) : Prop :=
  ∀ (A : Lc → Type) [∀ l, Fintype (A l)] (K : ∀ l, A l → Matrix (κ → F2) (κ → F2) ℂ),
    (∀ l, ∑ a, (K l a)ᴴ * K l a = 1) →
    (∀ l a, ManyBody.IsSupportedOn (K l a) (Pc.supp l)) →
    ∑ a : (∀ l, A l), star (Pc.krausOp K a) ⬝ᵥ Pc.krausOp K a = 1

omit [Fintype Lc] [DecidableEq Lc] in
theorem stepGadget_krausOp (L : CtrlLayer ι κ) (pos : κ → ι)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (r : κ → F2) (A : StepLoc Lc κ → Type)
    (K : ∀ l, A l → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ) (a : ∀ l, A l) :
    (stepGadget L pos Pc r).krausOp K a =
      contractX r * (prodML κ _ (fun k => K (Sum.inr (Sum.inr k)) (a (Sum.inr (Sum.inr k)))) *
        1 * (prodML κ _ (fun k => K (Sum.inr (Sum.inl k)) (a (Sum.inr (Sum.inl k)))) * L.mat)) *
        attach (Equiv.refl (ι ⊕ κ))
          (Pc.eval fun l => restrictLin Sum.inr (K (Sum.inl l) (a (Sum.inl l)))) := by
  simp only [LocGadget.krausOp, stepGadget, mlSumElim_apply, seqBilQ, LinearMap.flip_apply,
    LinearMap.mul_apply', layerQ, LinearMap.compMultilinearMap_apply, LinearMap.mulRight_apply,
    gadgetBil, LinearMap.mk₂_apply, MultilinearMap.compLinearMap_apply]

/-- **Trace preservation of one step**, over all records of its readout. -/
theorem isTPGadget_step (L : CtrlLayer ι κ) (pos : κ → ι) (Pc : LocGadget κ Lc ((κ → F2) → ℂ))
    (hPc : IsTPPrep Pc) : IsTPGadget fun r : κ → F2 => stepGadget L pos Pc r := by
  intro A _ K hK hS
  simp only [stepGadget_krausOp]
  set ζ : (∀ l, A l) → (κ → F2) → ℂ :=
    fun a => Pc.eval fun l => restrictLin Sum.inr (K (Sum.inl l) (a (Sum.inl l)))
  set U : (∀ l, A l) → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ := fun a =>
    prodML κ _ (fun k => K (Sum.inr (Sum.inr k)) (a (Sum.inr (Sum.inr k)))) * 1 *
      (prodML κ _ (fun k => K (Sum.inr (Sum.inl k)) (a (Sum.inr (Sum.inl k)))) * L.mat)
  -- the readout
  have h1 : ∑ r : κ → F2, ∑ a : (∀ l, A l),
      (contractX r * U a * attach (Equiv.refl (ι ⊕ κ)) (ζ a))ᴴ *
      (contractX r * U a * attach (Equiv.refl (ι ⊕ κ)) (ζ a)) =
      ∑ a : (∀ l, A l), (U a * attach (Equiv.refl (ι ⊕ κ)) (ζ a))ᴴ *
        (U a * attach (Equiv.refl (ι ⊕ κ)) (ζ a)) := by
    rw [Finset.sum_comm]
    simp only [Matrix.mul_assoc (contractX _)]
    exact sum_conj_mul_of_tp (fun a => U a * attach (Equiv.refl (ι ⊕ κ)) (ζ a))
      (fun _ r => contractX r) fun _ => sum_conjTranspose_contractX
  rw [h1]
  -- split the Kraus indices
  rw [← (Equiv.sumPiEquivProdPi A).symm.sum_comp, Fintype.sum_prod_type]
  -- the layers
  have hU : ∀ a₁ : (∀ l, A (Sum.inl l)), ∑ a₂ : (∀ l, A (Sum.inr l)),
      (U ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂)))ᴴ *
        U ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂)) = 1 := fun a₁ => by
    rw [← (Equiv.sumPiEquivProdPi fun l => A (Sum.inr l)).symm.sum_comp, Fintype.sum_prod_type]
    have hM := sum_conj_prodML (fun k => A (Sum.inr (Sum.inr k)))
      (fun k => K (Sum.inr (Sum.inr k))) fun k => hK _
    have hG := sum_conj_prodML (fun k => A (Sum.inr (Sum.inl k)))
      (fun k => K (Sum.inr (Sum.inl k))) fun k => hK _
    have h2 := sum_conj_mul_of_tp
      (fun b : (∀ k, A (Sum.inr (Sum.inl k))) =>
        prodML κ _ (fun k => K (Sum.inr (Sum.inl k)) (b k)) * L.mat)
      (fun _ (b : ∀ k, A (Sum.inr (Sum.inr k))) =>
        prodML κ _ (fun k => K (Sum.inr (Sum.inr k)) (b k)) * 1)
      fun _ => by simpa only [Matrix.mul_one] using hM
    refine Eq.trans ?_ (h2.trans ?_)
    · rfl
    · calc _ = (L.mat)ᴴ * (∑ b : (∀ k, A (Sum.inr (Sum.inl k))),
            (prodML κ _ fun k => K (Sum.inr (Sum.inl k)) (b k))ᴴ *
              prodML κ _ fun k => K (Sum.inr (Sum.inl k)) (b k)) * L.mat := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hG, Matrix.mul_one, CtrlLayer.conjTranspose_mat_mul]
  have h3 : ∀ a₁ : (∀ l, A (Sum.inl l)), ∑ a₂ : (∀ l, A (Sum.inr l)),
      (U ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂)) *
        attach (Equiv.refl (ι ⊕ κ)) (ζ ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂))))ᴴ *
      (U ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂)) *
        attach (Equiv.refl (ι ⊕ κ)) (ζ ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂)))) =
      (star (Pc.krausOp (fun l => restrictLin Sum.inr ∘ K (Sum.inl l)) a₁) ⬝ᵥ
        Pc.krausOp (fun l => restrictLin Sum.inr ∘ K (Sum.inl l)) a₁) • 1 := fun a₁ => by
    have hζ : ∀ a₂ : (∀ l, A (Sum.inr l)), ζ ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂)) =
        Pc.krausOp (fun l => restrictLin Sum.inr ∘ K (Sum.inl l)) a₁ := fun _ => rfl
    simp only [hζ]
    set E := attach (Equiv.refl (ι ⊕ κ))
      (Pc.krausOp (fun l => restrictLin Sum.inr ∘ K (Sum.inl l)) a₁)
    calc _ = Eᴴ * (∑ a₂ : (∀ l, A (Sum.inr l)), (U ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂)))ᴴ *
          U ((Equiv.sumPiEquivProdPi A).symm (a₁, a₂))) * E := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, conjTranspose_embedX_mul]
  simp only [h3, ← Finset.sum_smul]
  rw [hPc (fun l => A (Sum.inl l)) _ (fun l => ?_) (fun l a => ?_), one_smul]
  · exact sum_conj_restrictLin Sum.inr_injective (D := (Pc.supp l).image Sum.inr)
      (fun q hq => by
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hq
        exact ⟨w, rfl⟩) _ (hK _) fun a => hS 0 (Sum.inl l) a
  · exact restrictLin_isSupportedOn Sum.inr_injective (hS 0 (Sum.inl l) a)

end StepTP

/-! ### Trace preservation of the correction and of the Shor EC circuit -/

section ShorTP

variable {ι κ Lc : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lc] [DecidableEq Lc]

/-- **Trace preservation of the transversal correction.** -/
theorem isTPGadget_corr (D : Symp ι F2) :
    IsTPGadget fun _ : Unit => corrGadget (κ := κ) D := by
  intro A _ K hK hS
  have hrest : ∀ i, ∑ a, (restrictLin Sum.inl (K i a))ᴴ * restrictLin Sum.inl (K i a) = 1 :=
    fun i => sum_conj_restrictLin Sum.inl_injective (D := {Sum.inl i})
      (fun q hq => by rw [Finset.mem_singleton.1 hq]; exact ⟨i, rfl⟩) _ (hK i)
      fun a => hS () i a
  have hprod := sum_conj_prodML A (fun i a => restrictLin Sum.inl (K i a)) hrest
  have hu : (Pauli.toMatrix (GenPauli.ofSymp D))ᴴ * Pauli.toMatrix (GenPauli.ofSymp D) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.1 (Pauli.toMatrix_mem_unitaryGroup (GenPauli.ofSymp D))
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [Fintype.sum_unique]
  simp only [LocGadget.krausOp, corrGadget, LinearMap.compMultilinearMap_apply,
      LinearMap.mulRight_apply, MultilinearMap.compLinearMap_apply, conjTranspose_mul]
  calc _ = (Pauli.toMatrix (GenPauli.ofSymp D))ᴴ * (∑ a : (∀ i, A i),
        (prodML ι _ fun i => restrictLin Sum.inl (K i (a i)))ᴴ *
          prodML ι _ fun i => restrictLin Sum.inl (K i (a i))) *
        Pauli.toMatrix (GenPauli.ofSymp D) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hprod, Matrix.mul_one, hu]

/-- **Trace preservation of the Shor EC circuit**: with a trace-preserving cat preparation and
trace-preserving CP maps at all locations, the Kraus operators of the noisy circuit over all
records of the cat readouts form a trace-preserving family. -/
theorem isTPGadget_shor (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (hPc : IsTPPrep Pc) (m : ℕ)
    (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ) :
    IsTPGadget fun p : (Fin N → Fin m → κ → F2) × Unit =>
      shorCircuit L C Pc m δ t N fun i => extRec (extRec p.1 i) := by
  have hR : ∀ _ : ℕ, IsTPGadget fun ρr : Fin m → κ → F2 => roundGadget L C Pc m (extRec ρr) :=
    fun _ => isTPGadget_seq (fun j r => stepGadget (L j) (C j).pos Pc r)
      (fun j => isTPGadget_step (L j) (C j).pos Pc hPc) m
  have hS := isTPGadget_seq (fun (_ : ℕ) (ρr : Fin m → κ → F2) =>
    roundGadget L C Pc m (extRec ρr)) hR N
  exact IsTPGadget.then (T₂ := Unit) (A := fun ρ' : Fin N → Fin m → κ → F2 =>
    seqGadget (fun i => roundGadget L C Pc m (extRec (extRec ρ' i))) N)
    (B := fun ρ' _ => corrGadget (δ (agreed N t (recSynd m fun i => extRec (extRec ρ' i)))))
    hS fun _ => isTPGadget_corr _

end ShorTP

/-! ### The Shor EC circuit as a gadget -/

section ShorGadget

variable {ι κ Lc lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lc] [DecidableEq Lc] [Fintype lam] [DecidableEq lam]

/-- A trace-preserving family has a member. -/
theorem nonempty_of_sum_conj_eq_one {A : Type*} [Fintype A]
    {K : A → Matrix (ι → F2) (ι → F2) ℂ} (h : ∑ a, (K a)ᴴ * K a = 1) : Nonempty A := by
  by_contra hA
  rw [not_nonempty_iff] at hA
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- **The Kraus operators of CP faults act on the qubits of their locations**, as soon as every
location has a Kraus operator. -/
theorem isSupportedOn_of_isKrausFault {Q Loc W : Type*} [Fintype Q] [DecidableEq Q]
    [AddCommMonoid W] [Module ℂ W] {G : LocGadget Q Loc W} {Φ : Finset Loc}
    {A : Loc → Type*} {K : ∀ l, A l → Matrix (Q → F2) (Q → F2) ℂ} (hK : G.IsKrausFault Φ K)
    (hne : ∀ l, Nonempty (A l)) (l : Loc) (x : A l) :
    ManyBody.IsSupportedOn (K l x) (G.supp l) := by
  classical
  have h := hK (Function.update (fun l' => Classical.choice (hne l')) l x)
  by_cases hl : l ∈ Φ
  · have h1 := h.1 l hl
    simp only [Function.update_self] at h1
    exact ⟨h1.1, h1.2⟩
  · have h2 := h.2 l hl
    simp only [Function.update_self] at h2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
    rw [← hc]
    have h1 := (Matrix.isSupportedOn_one (X := fun _ : Q => F2) (G.supp l)).smul c
    exact ⟨h1.1, h1.2⟩

set_option synthInstance.maxSize 256 in
/-- **The Shor EC gadget** (Gottesman, Sections 12.2.1–12.2.2; Trivedi, NAT3045 (2026), Part 3,
§2.2): with `σ ()` faults, its Kraus families are indexed by the records `ρ` of all cat readouts
and a choice `a` of a Kraus operator at every location, and are the families
`(ρ, a) ↦ K_{ρ, a}` of the noisy Shor EC circuit for a fault path `Φ` of `σ ()` locations
carrying trace-preserving CP maps (Kraus operators `K l`), the same for all records. -/
def shorGadget (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (m : ℕ) (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ)
    (A : SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι → Type) [∀ l, Fintype (A l)] :
    FT.Gadget (Unit → ℕ) (ι → F2) (ι → F2) ((Fin N → Fin m → κ → F2) × ∀ l, A l) :=
  fun σ => {W | ∃ (Φ : Finset (SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι))
    (K : ∀ l, A l → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ), Φ.card = σ () ∧
    (∀ l, ∑ a, (K l a)ᴴ * K l a = 1) ∧
    (∀ ρ : Fin N → Fin m → κ → F2,
      (shorCircuit L C Pc m δ t N fun i => extRec (extRec ρ i)).IsKrausFault Φ K) ∧
    W = fun c => (shorCircuit L C Pc m δ t N fun i => extRec (extRec c.1 i)).krausOp K c.2}

set_option synthInstance.maxSize 256 in
/-- **The Shor EC gadget is trace preserving** when its cat preparation is. -/
theorem shorGadget_tp {L : ℕ → CtrlLayer ι κ} {C : ℕ → CatCircuit ι κ}
    {Pc : LocGadget κ Lc ((κ → F2) → ℂ)} (hTPc : IsTPPrep Pc) {m : ℕ}
    {δ : (Fin m → F2) → Symp ι F2} {t N : ℕ}
    {A : SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι → Type} [∀ l, Fintype (A l)] (σ : Unit → ℕ)
    {W : (Fin N → Fin m → κ → F2) × (∀ l, A l) → Matrix (ι → F2) (ι → F2) ℂ}
    (hW : W ∈ shorGadget L C Pc m δ t N A σ) : ∑ c, (W c)ᴴ * W c = 1 := by
  obtain ⟨Φ, K, -, hK, hKF, rfl⟩ := hW
  have hne : ∀ l, Nonempty (A l) := fun l => nonempty_of_sum_conj_eq_one (hK l)
  have h := isTPGadget_shor L C Pc hTPc m δ t N A K hK
    fun p l a => isSupportedOn_of_isKrausFault (hKF p.1) hne l a
  rw [Fintype.sum_prod_type] at h ⊢
  simpa only [Fintype.sum_unique] using h

set_option synthInstance.maxSize 256 in
/-- **Theorem 12.3 for the Shor EC gadget, as the conditions (EC-A) and (EC-B) on channels**
(Trivedi, NAT3045 (2026), Part 3, §2.2; Gottesman, Theorem 12.3 and Definitions 10.17–10.18):
under the hypotheses of `shorCircuit_hilbert_isFTECH` and a trace-preserving cat preparation,
the Shor EC gadget is a `t`-fault-tolerant error correction gadget for the code register of
every frame of least weight. -/
theorem shorGadget_isFTEC [Fintype κs] [DecidableEq κs]
    {S : StabCode ι} {L : ℕ → CtrlLayer ι κ} {C : ℕ → CatCircuit ι κ}
    (hLC : ∀ j k, ((L j).op k).toSymp = push (C j).pos (mask (Pi.single k 1) (C j).ctrl))
    (hS : ∀ j, (L j).word (fun _ => 1) ∈ S) {m t N : ℕ} {δ : (Fin m → F2) → Symp ι F2}
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hN : (t + 1) * (t + 1) ≤ N)
    (hδ : IsSympDecoder (fun j : Fin m => (C j).pauli) t δ) {Φc : Type*} {Gc : PrepGadget κ Φc}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0)
    {Pc : LocGadget κ Lc ((κ → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli κ), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (subState (catCode κ)) (Pc.pauliBranch Pf))
    (hTPc : IsTPPrep Pc) (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (A : SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι → Type)
    [∀ l, Fintype (A l)] :
    FT.IsFTEC t (F.codeReg z) (shorGadget L C Pc m δ t N A) := by
  refine FT.isFTEC_of_isFTECH F z (fun σ W hW c => ?_) fun σ W hW => shorGadget_tp hTPc σ hW
  obtain ⟨Φ, K, hΦ, -, hKF, rfl⟩ := hW
  rw [← hΦ]
  exact shorCircuit_hilbert_isFTECH hLC hS hM hd hN hδ hGc hPc F z hMin _ (hKF c.1) c.2

end ShorGadget

/-! ### The normalized ideal cat preparation -/

section NormalizedCat

variable {ι κ lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype lam] [DecidableEq lam]

/-- **The ideal preparation of a unit vector with a fault location on every qubit is trace
preserving.** -/
theorem isTPPrep_idealPrep (ζ : (κ → F2) → ℂ) (hζ : star ζ ⬝ᵥ ζ = 1) :
    IsTPPrep (idealPrep ζ) := by
  intro A _ K hK _
  have h := sum_conj_prodML A K hK
  have key : ∀ M : Matrix (κ → F2) (κ → F2) ℂ,
      star (M *ᵥ ζ) ⬝ᵥ (M *ᵥ ζ) = star ζ ⬝ᵥ ((Mᴴ * M) *ᵥ ζ) := fun M => by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  change ∑ a : (∀ l, A l), star ((prodML κ _ fun l => K l (a l)) *ᵥ ζ) ⬝ᵥ
    ((prodML κ _ fun l => K l (a l)) *ᵥ ζ) = 1
  simp only [key]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, h, Matrix.one_mulVec, hζ]

omit [Fintype lam] [DecidableEq lam] in
/-- A realization of a preparation of a state realizes the preparation of every multiple of it. -/
theorem realizesPrep_of_smul {Φ : Type*} {G : PrepGadget ι Φ} {s : ℕ} {c : ℂ}
    {χ ψ : (ι → F2) → ℂ} (h : RealizesPrep G s (c • χ) ψ) : RealizesPrep G s χ ψ := by
  obtain ⟨φ, hφ, a, rfl⟩ := h
  refine ⟨φ, hφ, a * c, ?_⟩
  rw [frameState, frameState, Matrix.mulVec_smul, smul_smul]

variable (κ) in
/-- **The normalized cat state** `(|0…0⟩ + |1…1⟩)/√2`. -/
noncomputable def normCat : (κ → F2) → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • subState (catCode κ)

theorem star_normCat_dotProduct [Nonempty κ] : star (normCat κ) ⬝ᵥ normCat κ = 1 := by
  classical
  have h01 : (0 : κ → F2) ≠ fun _ => 1 := fun h => by
    have := congrFun h (Classical.arbitrary κ)
    exact zero_ne_one this
  have hmem : ∀ x : κ → F2, x ∈ catCode κ ↔ x = 0 ∨ x = fun _ => 1 := fun x =>
    ⟨eq_zero_or_eq_one_of_mem_catCode, fun h => h.elim (fun h => h ▸ zero_mem _)
      fun h => h ▸ Submodule.mem_span_singleton_self _⟩
  have hsq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hterm : ∀ x : κ → F2, star (normCat κ x) * normCat κ x =
      (if x = 0 then 2⁻¹ else 0) + (if x = fun _ => 1 then 2⁻¹ else 0) := fun x => by
    simp only [normCat, Pi.smul_apply, smul_eq_mul, subState, hmem, star_mul']
    by_cases h0 : x = 0
    · subst h0
      simp only [true_or, ↓reduceIte, star_one, mul_one, h01, add_zero]
      exact hsq
    · by_cases h1 : x = fun _ => 1
      · subst h1
        simp only [h01.symm, or_true, ↓reduceIte, star_one, mul_one, zero_add]
        exact hsq
      · simp [h0, h1]
  simp only [dotProduct, Pi.star_apply, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  norm_num

/-- **Theorem 12.3 for the Shor EC gadget, unconditionally** (Trivedi, NAT3045 (2026), Part 3,
§2.2; Gottesman, Theorem 12.3): every stabilizer code `S` of distance at least `2 t + 1` on a
nonempty set of qubits has generators `g j ∈ S` spanning its stabilizer such that the Shor EC
gadget with one cat qubit per data qubit, normalized cats from the ideal cat preparation followed
by a fault location on each cat qubit, the minimum-weight decoder and `(t + 1)²` rounds satisfies
(EC-A) and (EC-B) for the code register of every frame of least weight. -/
theorem exists_shorGadget_isFTEC [Nonempty ι] [Fintype κs] [DecidableEq κs] (S : StabCode ι)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    ∃ (m : ℕ) (g : ℕ → Pauli ι) (k₀ : ℕ → Option ι),
      Submodule.span F2 (Set.range fun j : Fin m => (g j).toSymp) = S.hat ∧ (∀ j, g j ∈ S) ∧
      ∀ (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState), F.IsMinWeight →
        ∀ (A : SeqLoc (SeqLoc (StepLoc ι ι) m) ((t + 1) * (t + 1)) ⊕ ι → Type)
          [∀ l, Fintype (A l)],
          FT.IsFTEC t (F.codeReg z)
            (shorGadget (fun j => fullLayer (g j).toSymp (k₀ j))
              (fun j => CatCircuit.full (g j).toSymp) (idealPrep (normCat ι)) m
              (minWeightSympDecoder fun j : Fin m => (g j).toSymp) t ((t + 1) * (t + 1)) A) := by
  obtain ⟨m, g, k₀, hspan, hgS, hk₀⟩ := exists_fullCat_generators S
  refine ⟨m, g, k₀, hspan, hgS, fun F z hMin A _ => ?_⟩
  obtain ⟨hGc, -⟩ := idealCat_hyps (κ := ι) t
  exact shorGadget_isFTEC (fun j k => fullLayer_toSymp _ _ k)
    (fun j => (hk₀ j).symm ▸ hgS j)
    (by simpa only [CatCircuit.full_pauli] using hspan) hd le_rfl
    (by simpa only [CatCircuit.full_pauli] using isSympDecoder_minWeightSympDecoder _ t)
    hGc (fun _ _ hPf => realizesPrep_of_smul (idealPrep_realizesPrep _ hPf))
    (isTPPrep_idealPrep _ star_normCat_dotProduct) F z hMin A

end NormalizedCat

end AncCircuit

end PauliFrame
