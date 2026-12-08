/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertShorEC
import FTQCLean.FT.HierarchyTeleportation
import FTQCLean.FT.Gadget.BranchwiseEC

/-!
# The Shor EC circuit as a gadget: trace preservation, (EC-A) and (EC-B)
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
  simp only [← restrictLin_conjTranspose, ← restrictLin_mul he hD (hsupp _).conjTranspose,
    ← map_sum, hK, restrictLin_one he]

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

omit [DecidableEq ι] [DecidableEq κ] in
/-- Sums over the basis states of data and ancilla. -/
theorem sum_sumElim {α : Type*} [AddCommMonoid α] (F : (ι ⊕ κ → F2) → α) :
    ∑ t, F t = ∑ d, ∑ c, F (Sum.elim d c) := by
  rw [← (Equiv.sumArrowEquivProdArrow ι κ F2).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumElim_eq_sumElim_iff {d d' : ι → F2} {c c' : κ → F2} :
    (Sum.elim d c : ι ⊕ κ → F2) = Sum.elim d' c' ↔ d = d' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun k => congrFun h (Sum.inr k)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [DecidableEq ι] in
theorem contractX_apply (r : κ → F2) (d : ι → F2) (c : κ → F2) (d' : ι → F2) :
    contractX r d (Sum.elim d' c) = if d = d' then hadRow r c else 0 := by
  rw [contractX, LinearMap.toMatrix'_apply]
  change ∑ c', hadRow r c' * Pi.single (M := fun _ => ℂ) (Sum.elim d' c) 1 (Sum.elim d c') = _
  simp only [Pi.single_apply, sumElim_eq_sumElim_iff, mul_ite, mul_one, mul_zero]
  by_cases h : d = d'
  · simp [h]
  · simp [h]

omit [DecidableEq ι] in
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
  simp only [h1, ← Finset.mul_sum, HierarchyTeleportation.sum_neg_one_pow_dotProduct]
  have hcc : c + c' = 0 ↔ c = c' := by
    constructor
    · intro h
      funext k
      have := congrFun h k
      simp only [Pi.add_apply, Pi.zero_apply] at this
      exact (CharTwo.add_eq_zero.1 this)
    · rintro rfl
      exact CharTwo.add_self_eq_zero c
  by_cases h : c = c'
  · rw [if_pos (hcc.2 h), if_pos h, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
  · rw [if_neg (fun h' => h (hcc.1 h')), if_neg h, mul_zero]

omit [DecidableEq ι] in
/-- **The transversal `X` readout of the ancilla is a complete measurement.** -/
theorem sum_conjTranspose_contractX :
    ∑ r : κ → F2, (contractX (ι := ι) r)ᴴ * contractX r = 1 := by
  ext t t'
  rw [eq_sumElim t, eq_sumElim t']
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, contractX_apply,
    Matrix.one_apply, sumElim_eq_sumElim_iff]
  rw [Finset.sum_comm]
  simp only [star_ite, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : (fun i => t (Sum.inl i)) = fun i => t' (Sum.inl i)
  · simp only [h, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, true_and]
    rw [Finset.sum_eq_single (fun i => t' (Sum.inl i)) (fun d _ hd => by simp [Ne.symm hd])
      (by simp)]
    simp only [↓reduceIte]
    exact star_hadRow_mul_hadRow_sum _ _
  · simp only [h, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : d = fun i => t (Sum.inl i)
    · subst h1
      simp [h]
    · simp [Ne.symm h1]

end StepPieces

end AncCircuit

end PauliFrame
