/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.FactoryA
import FTQCLean.FT.LineCP5.MagicTolerant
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

/-! ### Branches of programs -/

section Generic

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- The Kraus operator of a location is that of the Clifford class without flags. -/
theorem kraus_eq_skraus (b : Bool) (op : Op Q) (f : Fault) (c : Bool) :
    CSSTower.kraus b op f c = STower.skraus b false false false op f c := by
  cases op <;> rfl

/-- The Kraus operator of a branch is that of the Clifford class without flags. -/
theorem kprod_eq_skprod (β : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (m : L → Bool) :
    kprod β F P m = STower.skprod β (fun _ => false) (fun _ => false) (fun _ => false) F P m := by
  unfold kprod STower.skprod
  congr 1
  funext M x
  rw [kraus_eq_skraus]

/-- **The Kraus operator of a concatenation**: the second program after the first. -/
theorem kprod_append (β : L → Bool) (F : L → Fault) (P P' : List (L × Op Q)) (m : L → Bool) :
    kprod β F (P ++ P') m = kprod β F P' m * kprod β F P m := by
  unfold kprod
  rw [List.foldl_append, DistillCircuit.foldl_kmul]

/-- Relabelling the locations of a program. -/
theorem kprod_mapL {L' : Type} (lab : L → L') (β : L' → Bool) (F : L' → Fault)
    (P : List (L × Op Q)) (m : L' → Bool) :
    kprod β F (P.map fun x => (lab x.1, x.2)) m = kprod (β ∘ lab) (F ∘ lab) P (m ∘ lab) := by
  simp only [kprod, List.foldl_map]
  rfl

/-- **A program moved along an injective map of qubits** acts as its Kraus operators tensored
with the identity. -/
theorem kprod_map {Q' L' : Type} [Fintype Q'] [DecidableEq Q'] (lab : L → L') (g : Q → Q')
    (hg : Function.Injective g) (β : L' → Bool) (P : List (L × Op Q)) (m : L' → Bool) :
    kprod β 0 (P.map fun x => (lab x.1, x.2.map g hg)) m =
      DistillTower.liftM g (kprod (β ∘ lab) 0 P (m ∘ lab)) := by
  have e : (P.map fun x => (lab x.1, x.2.map g hg)) =
      (P.map fun x => (x.1, x.2.map g hg)).map fun x => (lab x.1, x.2) := by
    rw [List.map_map]
    rfl
  rw [e, kprod_mapL, kprod_eq_skprod, kprod_eq_skprod, DistillTower.liftM_skprod hg]
  rfl

/-- **`K ⊗ 1` on a product vector**: if `h` does not depend on the qubits of the image of `g`,
`(K ⊗ 1) (a ⊗ h) = (K a) ⊗ h`. -/
theorem liftM_mulVec_prod {Q' : Type} [Fintype Q'] [DecidableEq Q'] {g : Q → Q'}
    (hg : Function.Injective g) (K : Matrix (Q → F2) (Q → F2) ℂ) (a : (Q → F2) → ℂ)
    (h : (Q' → F2) → ℂ) (hh : ∀ u σ, h (Function.extend g u σ) = h σ) (σ : Q' → F2) :
    (DistillTower.liftM g K *ᵥ fun τ => a (τ ∘ g) * h τ) σ = (K *ᵥ a) (σ ∘ g) * h σ := by
  rw [DistillTower.liftM_mulVec hg]
  simp only [DistillTower.extend_comp hg, hh, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The squared norm of a vector as a dot product. -/
theorem sum_norm_sq_eq_re {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ∑ i, ‖v i‖ ^ 2 = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **A location is an instrument**: summed over its outcome, it keeps the squared norm. -/
theorem sum_norm_kraus_mulVec (b : Bool) (op : Op Q) (f : Fault) (u : (Q → F2) → ℂ) :
    ∑ c, ∑ σ, ‖(CSSTower.kraus b op f c *ᵥ u) σ‖ ^ 2 = ∑ σ, ‖u σ‖ ^ 2 := by
  have e : ∀ c, ∑ σ, ‖(CSSTower.kraus b op f c *ᵥ u) σ‖ ^ 2 =
      (star u ⬝ᵥ (((CSSTower.kraus b op f c)ᴴ * CSSTower.kraus b op f c) *ᵥ u)).re := fun c => by
    rw [sum_norm_sq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  simp only [e, ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec,
    CSSTower.sum_kraus_conjTranspose_mul, Matrix.one_mulVec, sum_norm_sq_eq_re]

/-- The Kraus operator of a branch depends on the bases of the locations of the program only. -/
theorem kprod_congr_bas {β β' : L → Bool} (F : L → Fault) {P : List (L × Op Q)}
    (h : ∀ x ∈ P, β x.1 = β' x.1) (m : L → Bool) : kprod β F P m = kprod β' F P m := by
  unfold kprod
  exact CSSTower.foldl_congr_mem (fun x hx M => by rw [h x hx]) 1

/-- Averaging out a fresh bit, for real weights. -/
theorem sum_flip_real [Fintype L] [DecidableEq L] (l : L) (G : (L → Bool) → Bool → ℝ)
    (hG : ∀ ω c b, G (Function.update ω l c) b = G ω b) :
    2 * ∑ ω, G ω (ω l) = ∑ ω, ∑ b, G ω b := by
  have h := CSSTower.sum_flip l (fun ω b => (G ω b : ℂ)) fun ω c b => by simp only [hG]
  simp only [smul_eq_mul] at h
  exact_mod_cast h

/-- **Programs with causal bases keep the squared norm**, summed over the branches: the basis
of every location depends only on the outcomes of the locations of smaller rank, and the
program is in the order of the ranks. -/
theorem sum_norm_kprod_mulVec [Fintype L] [DecidableEq L] (rk : L → ℕ)
    (β : (L → Bool) → L → Bool)
    (hβ : ∀ μ μ' l, (∀ j, rk j < rk l → μ j = μ' j) → β μ l = β μ' l) (v : (Q → F2) → ℂ) :
    ∀ P : List (L × Op Q), (P.map Prod.fst).Nodup →
      P.Pairwise (fun x y => rk x.1 ≤ rk y.1) →
      (2 : ℝ) ^ P.length * ∑ μ, ∑ σ, ‖(kprod (β μ) 0 P μ *ᵥ v) σ‖ ^ 2 =
        2 ^ Fintype.card L * ∑ σ, ‖v σ‖ ^ 2 := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _
    simp [kprod, Finset.sum_const, Finset.card_univ, Fintype.card_bool]
  | append_singleton P x ih =>
    intro hP hs
    rw [List.map_append, List.nodup_append] at hP
    have hx : x.1 ∉ P.map Prod.fst := fun h => hP.2.2 _ h _ (by simp) rfl
    rw [List.pairwise_append] at hs
    have hle : ∀ y ∈ P, rk y.1 ≤ rk x.1 := fun y hy => hs.2.2 y hy x (by simp)
    set G : (L → Bool) → Bool → ℝ := fun μ b =>
      ∑ σ, ‖(CSSTower.kraus (β μ x.1) x.2 0 b *ᵥ (kprod (β μ) 0 P μ *ᵥ v)) σ‖ ^ 2 with hGdef
    have hβx : ∀ μ c, β (Function.update μ x.1 c) x.1 = β μ x.1 := fun μ c =>
      hβ _ _ _ fun j hj => Function.update_of_ne (by rintro rfl; omega) _ _
    have hK : ∀ μ c, kprod (β (Function.update μ x.1 c)) 0 P (Function.update μ x.1 c) =
        kprod (β μ) 0 P μ := fun μ c => by
      rw [CSSTower.kprod_update _ _ hx]
      exact kprod_congr_bas _ (fun y hy => hβ _ _ _ fun j hj => Function.update_of_ne
        (by rintro rfl; have := hle y hy; omega) _ _) _
    have hG : ∀ μ c b, G (Function.update μ x.1 c) b = G μ b := fun μ c b => by
      simp only [G, hβx, hK]
    have e : ∀ μ, ∑ σ, ‖(kprod (β μ) 0 (P ++ [x]) μ *ᵥ v) σ‖ ^ 2 = G μ (μ x.1) := fun μ => by
      rw [CSSTower.kprod_snoc, ← Matrix.mulVec_mulVec]
      rfl
    rw [Finset.sum_congr rfl fun μ _ => e μ, List.length_append, List.length_singleton,
      pow_succ (2 : ℝ) P.length, mul_assoc, sum_flip_real x.1 G hG]
    simp only [hGdef, sum_norm_kraus_mulVec]
    exact ih hP.1 hs.1

/-- **Complete programs with causal bases keep the squared norm**, summed over the branches. -/
theorem sum_norm_kprod_mulVec_of_complete [Fintype L] [DecidableEq L] (rk : L → ℕ)
    (β : (L → Bool) → L → Bool)
    (hβ : ∀ μ μ' l, (∀ j, rk j < rk l → μ j = μ' j) → β μ l = β μ' l) (v : (Q → F2) → ℂ)
    (P : List (L × Op Q)) (hP : (P.map Prod.fst).Nodup) (hc : ∀ l, l ∈ P.map Prod.fst)
    (hs : P.Pairwise (fun x y => rk x.1 ≤ rk y.1)) :
    ∑ μ, ∑ σ, ‖(kprod (β μ) 0 P μ *ᵥ v) σ‖ ^ 2 = ∑ σ, ‖v σ‖ ^ 2 := by
  have h := sum_norm_kprod_mulVec rk β hβ v P hP hs
  have hl : P.length = Fintype.card L := by
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hP,
      ← Finset.card_univ]
    congr 1
    exact Finset.eq_univ_iff_forall.mpr fun l => List.mem_toFinset.mpr (hc l)
  rw [hl] at h
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h

omit [Fintype Q] [DecidableEq Q] in
/-- A location moved along an injective map of qubits is a measurement exactly when the
original one is. -/
theorem isMeas_map {Q' : Type} (g : Q → Q') (hg : Function.Injective g)
    (op : Op Q) : HTower.isMeas (op.map g hg) = HTower.isMeas op := by
  cases op <;> rfl

omit [Fintype Q] [DecidableEq Q] in
/-- **Records of fault-free branches** agree at two labels with the same outcome when both
labels are measurements or neither is. -/
theorem qrec_zero_eq {L' Q' : Type} [DecidableEq L] [DecidableEq L'] {P : List (L × Op Q)}
    {P' : List (L' × Op Q')} (hP : (P.map Prod.fst).Nodup) (hP' : (P'.map Prod.fst).Nodup)
    (β : L → Bool) (β' : L' → Bool) {m : L → Bool} {m' : L' → Bool} {l : L} {l' : L'}
    (hm : m l = m' l')
    (h : (∃ x ∈ P, x.1 = l ∧ HTower.isMeas x.2 = true) ↔
      ∃ x ∈ P', x.1 = l' ∧ HTower.isMeas x.2 = true) :
    qrec β 0 P m l = qrec β' 0 P' m' l' := by
  rw [DistillTower.qrec_zero _ _ hP, DistillTower.qrec_zero _ _ hP', hm]
  have e : (P.any fun x => decide (x.1 = l) && HTower.isMeas x.2) =
      P'.any fun x => decide (x.1 = l') && HTower.isMeas x.2 := by
    rw [Bool.eq_iff_iff]
    simpa [List.any_eq_true] using h
  rw [e]

/-- **`K ⊗ 1` on a product over a family**: if every factor but the one of `s` and the last
factor do not depend on the qubits of the image of `g`, `K ⊗ 1` acts on the factor of `s`. -/
theorem liftM_mulVec_prod_fam {Q' ι : Type} [Fintype Q'] [DecidableEq Q'] [Fintype ι]
    {g : Q → Q'} (hg : Function.Injective g) (K : Matrix (Q → F2) (Q → F2) ℂ)
    (a : (Q → F2) → ℂ) (c c' : ι → (Q' → F2) → ℂ) (Z : (Q' → F2) → ℂ) (s : ι)
    (hc : ∀ σ, c s σ = a (σ ∘ g)) (hc' : ∀ σ, c' s σ = (K *ᵥ a) (σ ∘ g))
    (hcc : ∀ t, t ≠ s → c' t = c t)
    (hinv : ∀ t, t ≠ s → ∀ u σ, c t (Function.extend g u σ) = c t σ)
    (hZ : ∀ u σ, Z (Function.extend g u σ) = Z σ) :
    (DistillTower.liftM g K *ᵥ fun σ => (∏ t, c t σ) * Z σ) = fun σ => (∏ t, c' t σ) * Z σ := by
  classical
  have e : (fun σ => (∏ t, c t σ) * Z σ) =
      fun σ => a (σ ∘ g) * ((∏ t ∈ univ.erase s, c t σ) * Z σ) := funext fun σ => by
    rw [← Finset.mul_prod_erase univ _ (mem_univ s), hc, mul_assoc]
  funext σ
  rw [e, liftM_mulVec_prod hg K a _ (fun u σ => by
    rw [Finset.prod_congr rfl fun t ht => hinv t (ne_of_mem_erase ht) u σ, hZ]),
    ← Finset.mul_prod_erase univ (fun t => c' t σ) (mem_univ s), hc', mul_assoc,
    Finset.prod_congr rfl fun t ht => congrFun (hcc t (ne_of_mem_erase ht)) σ]

omit [Fintype Q] [DecidableEq Q] in
/-- The values of `Function.extend g u σ` off the image of `g` are those of `σ`. -/
theorem comp_extend_of_ne {Q' P : Type} {g : Q → Q'} {e : P → Q'} (h : ∀ p q, e p ≠ g q)
    (u : Q → F2) (σ : Q' → F2) : Function.extend g u σ ∘ e = σ ∘ e :=
  funext fun p => Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => h p q hq.symm

/-- **The squared norm of a product vector** on two systems is the product of the squared
norms. -/
theorem sum_norm_sq_sum_type {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (a : (A → F2) → ℂ) (b : (B → F2) → ℂ) :
    ∑ σ : A ⊕ B → F2, ‖a (σ ∘ Sum.inl) * b (σ ∘ Sum.inr)‖ ^ 2 =
      (∑ σ, ‖a σ‖ ^ 2) * ∑ τ, ‖b τ‖ ^ 2 := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B F2) _ _ fun σ => by
    rw [norm_mul, mul_pow]
    rfl

omit [Fintype Q] [DecidableEq Q] in
/-- Relabelling the locations injectively and moving them along a map that keeps
measurements. -/
theorem exists_meas_map {L' Q' : Type} {lab : L → L'} (hlab : Function.Injective lab)
    (φ : Op Q → Op Q') (hφ : ∀ op, HTower.isMeas (φ op) = HTower.isMeas op)
    (P : List (L × Op Q)) (l : L) :
    (∃ x ∈ P.map (fun x => (lab x.1, φ x.2)), x.1 = lab l ∧ HTower.isMeas x.2 = true) ↔
      ∃ x ∈ P, x.1 = l ∧ HTower.isMeas x.2 = true := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hl, hm⟩
    exact ⟨x, hx, hlab hl, by rwa [hφ] at hm⟩
  · rintro ⟨x, hx, rfl, hm⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl, by rwa [hφ]⟩

omit [Fintype Q] [DecidableEq Q] in
/-- The locations of a concatenation of programs with a given label all lie in the program of
the block that owns the label. -/
theorem exists_meas_flatMap {ι : Type} (bs : List ι) (f : ι → List (L × Op Q)) {s : ι}
    (hs : s ∈ bs) {l : L} (h : ∀ t ∈ bs, ∀ x ∈ f t, x.1 = l → t = s) :
    (∃ x ∈ bs.flatMap f, x.1 = l ∧ HTower.isMeas x.2 = true) ↔
      ∃ x ∈ f s, x.1 = l ∧ HTower.isMeas x.2 = true := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨x, ⟨t, ht, hx⟩, hl, hm⟩
    obtain rfl := h t ht x hx hl
    exact ⟨x, hx, hl, hm⟩
  · rintro ⟨x, hx, hl, hm⟩
    exact ⟨x, ⟨s, hs, hx⟩, hl, hm⟩

/-- **`K ⊗ 1` on a product vector** of two systems. -/
theorem liftM_inl_mulVec {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (K : Matrix (A → F2) (A → F2) ℂ) (a : (A → F2) → ℂ) (b : (B → F2) → ℂ) :
    (DistillTower.liftM Sum.inl K *ᵥ fun σ : A ⊕ B → F2 => a (σ ∘ Sum.inl) * b (σ ∘ Sum.inr)) =
      fun σ => (K *ᵥ a) (σ ∘ Sum.inl) * b (σ ∘ Sum.inr) :=
  funext fun σ => liftM_mulVec_prod Sum.inl_injective K a (fun τ => b (τ ∘ Sum.inr))
    (fun u σ => by rw [comp_extend_of_ne fun _ _ => Sum.inr_ne_inl]) σ

/-- A sum over the functions on a sum type, as a double sum. -/
theorem sum_sumArrow {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (g : (A ⊕ B → Bool) → ℝ) : ∑ m, g m = ∑ μ, ∑ m₁, g (Sum.elim m₁ μ) := by
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B Bool) g
    (fun p => g (Sum.elim p.1 p.2)) fun m => congrArg g (Sum.elim_comp_inl_inr m).symm,
    Fintype.sum_prod_type, Finset.sum_comm]

end Generic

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

/-- **The outcome distribution as a sum over the branches**: the record of a fault-free branch
does not depend on the bases. -/
theorem lawOn_eq [DecidableEq Out] (H : FCirc Out) (f : H.S → Bool) (w : H.S → F2 → ℂ)
    (x : Out) : H.lawOn f w x = ∑ m, if H.ro f (qrec (fun _ => false) 0 H.prog m) = x then
      ∑ σ, ‖(kprod (H.bas f (qrec (fun _ => false) 0 H.prog m)) 0 H.prog m *ᵥ H.inVec w) σ‖ ^ 2
      else 0 := by
  have hq : ∀ r m, qrec (H.bas f r) 0 H.prog m = qrec (fun _ => false) 0 H.prog m :=
    fun r m => BS5Compile.qrec_basis _ _ _ _
  have e : ∀ r, (if H.ro f r = x then ∑ m, if qrec (fun _ => false) 0 H.prog m = r then
      ∑ σ, ‖(kprod (H.bas f r) 0 H.prog m *ᵥ H.inVec w) σ‖ ^ 2 else 0 else 0) =
      ∑ m, if qrec (fun _ => false) 0 H.prog m = r then (if H.ro f r = x then
        ∑ σ, ‖(kprod (H.bas f r) 0 H.prog m *ᵥ H.inVec w) σ‖ ^ 2 else 0) else 0 := fun r => by
    by_cases h : H.ro f r = x <;> simp [h]
  simp only [lawOn, hq, e]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- The outcome distribution is quadratic in the input. -/
theorem lawOn_congr_smul [DecidableEq Out] (H : FCirc Out) (f : H.S → Bool)
    {w w' : H.S → F2 → ℂ} (C : ℂ) (hw : H.inVec w = C • H.inVec w') (x : Out) :
    H.lawOn f w x = ‖C‖ ^ 2 * H.lawOn f w' x := by
  simp only [lawOn, hw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum, mul_ite, mul_zero]

/-- The input of slot vectors with scalars. -/
theorem inVec_smul (H : FCirc Out) (c : H.S → ℂ) (w : H.S → F2 → ℂ) :
    H.inVec (fun s => c s • w s) = (∏ s, c s) • H.inVec w := by
  funext σ
  simp only [inVec, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_assoc]

/-- **Tolerance up to scalars**: the outcome distribution is `P` when the slots outside a set
of `𝔅` hold multiples of their magic states. -/
theorem Tol.lawOn_of_smul [DecidableEq Out] {H : FCirc Out} {𝔅 : Finset H.S → Prop}
    {P : Out → ℝ} (h : H.Tol 𝔅 P) {B : Finset H.S} (hB : 𝔅 B) (f : H.S → Bool)
    (ν : H.S → F2 → ℂ) (hν : ∀ s, s ∉ B → ∃ c : ℂ, ν s = c • magZ (H.kind s) (f s))
    (x : Out) : H.lawOn f ν x = P x * ∑ σ, ‖H.inVec ν σ‖ ^ 2 := by
  classical
  choose! c hc using hν
  have e : ν = fun s => (if s ∈ B then 1 else c s) •
      if s ∈ B then ν s else magZ (H.kind s) (f s) := funext fun s => by
    by_cases hs : s ∈ B <;> simp [hs, hc]
  have hw := H.inVec_smul (fun s => if s ∈ B then 1 else c s)
    fun s => if s ∈ B then ν s else magZ (H.kind s) (f s)
  rw [← e] at hw
  rw [H.lawOn_congr_smul f _ hw, h B hB f _ (fun s hs => by simp [hs]), hw]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

/-- The input on a configuration with the qubits that are not slots in `|0⟩`. -/
theorem inVec_of_zero (H : FCirc Out) (w : H.S → F2 → ℂ) (σ : H.Q → F2)
    (hz : ∀ q, q ∉ Set.range H.sq → σ q = 0) : H.inVec w σ = ∏ s, w s (σ (H.sq s)) := by
  simp only [inVec]
  rw [ite_eq_left hz, mul_one]

/-- The input vanishes on a configuration with a qubit that is not a slot in `|1⟩`. -/
theorem inVec_of_ne (H : FCirc Out) (w : H.S → F2 → ℂ) {σ : H.Q → F2} {q : H.Q}
    (hq : q ∉ Set.range H.sq) (hσ : σ q ≠ 0) : H.inVec w σ = 0 := by
  simp only [inVec]
  rw [ite_eq_right fun h => hσ (h q hq), mul_zero]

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

/-- The rounds are those of distinct slots. -/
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

/-- The position of a slot is less than the number of slots. -/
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

section Rounds

/-- The labels of the rounds. -/
abbrev RL : Type := F.Y × YLoc ⊕ F.A × ALoc

/-- The program of the round of a slot, with the labels of the rounds. -/
def bprog : F.S → List (F.RL × Op F.DQ)
  | .inl y => yProg.map fun x => (.inl (y, x.1), x.2.map (F.yEmb y) (F.yEmb_injective y))
  | .inr a => aProg.map fun x => (.inr (a, x.1), x.2.map (F.aEmb a) (F.aEmb_injective a))

/-- The program of the rounds. -/
noncomputable def rprog : List (F.RL × Op F.DQ) := F.blocks.flatMap F.bprog

/-- The bases of the rounds, on their outcomes. -/
noncomputable def rbas (μ : F.RL → Bool) : F.RL → Bool
  | .inl (_, l) => yBas l
  | .inr (a, l) => aBas (qrec (fun _ => false) 0 aProg fun l' => μ (.inr (a, l'))) l

/-- **The frame bits of the old slots**, from the frame bits `f` of the new slots and the
outcomes `μ` of the rounds. -/
noncomputable def rfr (f : F.DY ⊕ F.DA → Bool) (μ : F.RL → Bool) : F.S → Bool
  | .inl y => yFrame (fun i => f (.inl (.inl (y, i))))
      (qrec yBas 0 yProg fun l => μ (.inl (y, l)))
  | .inr a => aFrame (fun i => f (.inr (a, i))) (fun i => f (.inl (.inr (a, i))))
      (qrec (fun _ => false) 0 aProg fun l => μ (.inr (a, l)))

/-- The round of a slot is its program with the labels of the rounds. -/
theorem blockProg_eq (s : F.S) :
    F.blockProg s = (F.bprog s).map fun x => (.inr x.1, x.2) := by
  rcases s with y | a <;> simp [blockProg, bprog, List.map_map, Function.comp_def]

/-- The rounds of all slots are the program of the rounds. -/
theorem flatMap_blockProg :
    F.blocks.flatMap F.blockProg = F.rprog.map fun x => (.inr x.1, x.2) := by
  rw [rprog, List.map_flatMap]
  congr 1
  funext s
  exact F.blockProg_eq s

/-- The program after a round: the program of the rounds, then the old program. -/
theorem dprog_eq : F.dprog = F.rprog.map (fun x => (.inr x.1, x.2)) ++
    F.prog.map fun x => (.inl x.1, x.2.map Sum.inl Sum.inl_injective) := by
  rw [dprog, flatMap_blockProg]

/-- The label of a location of the round of a slot names that slot. -/
theorem fst_mem_bprog {s : F.S} {x : F.RL × Op F.DQ} (hx : x ∈ F.bprog s) :
    Sum.map Prod.fst Prod.fst x.1 = s := by
  rcases s with y | a <;> simp only [bprog, List.mem_map] at hx <;> obtain ⟨z, -, rfl⟩ := hx <;>
    rfl

/-- The locations of the rounds have distinct labels. -/
theorem nodup_rprog : (F.rprog.map Prod.fst).Nodup := by
  have h := F.nodup_dprog
  rw [dprog_eq, List.map_append, List.nodup_append, List.map_map] at h
  exact (List.nodup_map_iff Sum.inr_injective).mp (by
    simpa [List.map_map, Function.comp_def] using h.1)

/-- Every label of the rounds is the label of a location. -/
theorem complete_rprog (r : F.RL) : r ∈ F.rprog.map Prod.fst := by
  have h := F.complete_dprog (.inr r)
  rw [dprog_eq, List.map_append, List.mem_append] at h
  rcases h with h | h
  · simpa [List.map_map] using h
  · simp at h

/-- The rounds are in the order of their ranks. -/
theorem sorted_rprog : F.rprog.Pairwise fun x y => F.drk (.inr x.1) ≤ F.drk (.inr y.1) := by
  have h := F.sorted_rounds
  rw [flatMap_blockProg, List.pairwise_map] at h
  exact h

/-- The bases of the rounds are causal for the ranks of the rounds. -/
theorem rbas_causal (μ μ' : F.RL → Bool) (l : F.RL)
    (h : ∀ j, F.drk (.inr j) < F.drk (.inr l) → μ j = μ' j) : F.rbas μ l = F.rbas μ' l := by
  rcases l with ⟨y, l⟩ | ⟨a, l⟩
  · rfl
  · cases l
    case mY i =>
      simp only [rbas, aBas]
      rw [DistillTower.qrec_zero _ _ nodup_aProg, DistillTower.qrec_zero _ _ nodup_aProg,
        h (.inr (a, .mA i)) (by simp only [drk, aStage]; omega)]
    all_goals simp only [rbas, aBas]

/-- The record of a fault-free branch at an old location. -/
theorem qrec_dprog_inl (m : F.DL → Bool) (l : F.L) :
    qrec (fun _ => false) 0 F.dprog m (.inl l) =
      qrec (fun _ => false) 0 F.prog (fun l => m (.inl l)) l := by
  refine qrec_zero_eq F.nodup_dprog F.nodup _ _ rfl ((?_ : _ ↔ _).trans
    (exists_meas_map (lab := (Sum.inl : F.L → F.DL)) (Q' := F.DQ)
      (φ := fun op => op.map Sum.inl Sum.inl_injective) Sum.inl_injective
      (isMeas_map _ _) F.prog l))
  rw [dprog_eq]
  simp only [List.mem_append, or_and_right, exists_or]
  refine or_iff_right ?_
  simp

/-- The record of a fault-free branch at a location of the rounds. -/
theorem qrec_dprog_inr (m : F.DL → Bool) (r : F.RL) :
    qrec (fun _ => false) 0 F.dprog m (.inr r) =
      qrec (fun _ => false) 0 F.rprog (fun r => m (.inr r)) r := by
  refine qrec_zero_eq F.nodup_dprog F.nodup_rprog _ _ rfl ((?_ : _ ↔ _).trans
    (exists_meas_map (lab := (Sum.inr : F.RL → F.DL)) (φ := id) Sum.inr_injective
      (fun _ => rfl) F.rprog r))
  rw [dprog_eq]
  simp only [List.mem_append, or_and_right, exists_or]
  refine or_iff_left ?_
  simp

/-- The record of the rounds at a round `|Y⟩` is the record of that round. -/
theorem qrec_rprog_y (μ : F.RL → Bool) (y : F.Y) (l : YLoc) :
    qrec (fun _ => false) 0 F.rprog μ (.inl (y, l)) =
      qrec yBas 0 yProg (fun l => μ (.inl (y, l))) l := by
  refine qrec_zero_eq F.nodup_rprog nodup_yProg _ _ rfl ?_
  rw [rprog, exists_meas_flatMap _ _ (F.mem_blocks (.inl y)) fun t _ x hx hl => by
    rw [← F.fst_mem_bprog hx, hl]
    rfl]
  exact exists_meas_map (lab := fun l => (.inl (y, l) : F.RL))
    (φ := fun op => op.map (F.yEmb y) (F.yEmb_injective y)) (fun l l' h => by simpa using h)
    (isMeas_map _ _) yProg l

/-- The record of the rounds at a round `|A⟩` is the record of that round. -/
theorem qrec_rprog_a (μ : F.RL → Bool) (a : F.A) (l : ALoc) :
    qrec (fun _ => false) 0 F.rprog μ (.inr (a, l)) =
      qrec (fun _ => false) 0 aProg (fun l => μ (.inr (a, l))) l := by
  refine qrec_zero_eq F.nodup_rprog nodup_aProg _ _ rfl ?_
  rw [rprog, exists_meas_flatMap _ _ (F.mem_blocks (.inr a)) fun t _ x hx hl => by
    rw [← F.fst_mem_bprog hx, hl]
    rfl]
  exact exists_meas_map (lab := fun l => (.inr (a, l) : F.RL))
    (φ := fun op => op.map (F.aEmb a) (F.aEmb_injective a)) (fun l l' h => by simpa using h)
    (isMeas_map _ _) aProg l

/-- The frame bits of the old slots on a fault-free branch. -/
theorem dfr_qrec (f : F.DY ⊕ F.DA → Bool) (m : F.DL → Bool) :
    F.dfr f (qrec (fun _ => false) 0 F.dprog m) = F.rfr f fun r => m (.inr r) := by
  funext s
  rcases s with y | a <;> simp only [dfr, rfr, qrec_dprog_inr, qrec_rprog_y, qrec_rprog_a]

/-- **The Kraus operator of a branch after a round**: the rounds, then the old program on the
frame bits read from the rounds. -/
theorem kprod_dprog (f : F.DY ⊕ F.DA → Bool) (m : F.DL → Bool) :
    kprod (F.dbas f (qrec (fun _ => false) 0 F.dprog m)) 0 F.dprog m =
      DistillTower.liftM Sum.inl (kprod (F.bas (F.rfr f fun r => m (.inr r))
        (qrec (fun _ => false) 0 F.prog fun l => m (.inl l))) 0 F.prog fun l => m (.inl l)) *
      kprod (F.rbas fun r => m (.inr r)) 0 F.rprog fun r => m (.inr r) := by
  have e := kprod_append (F.dbas f (qrec (fun _ => false) 0 F.dprog m)) 0
    (F.rprog.map fun x => (.inr x.1, x.2))
    (F.prog.map fun x => (.inl x.1, x.2.map Sum.inl Sum.inl_injective)) m
  rw [← dprog_eq] at e
  have h1 : F.dbas f (qrec (fun _ => false) 0 F.dprog m) ∘ Sum.inl =
      F.bas (F.rfr f fun r => m (.inr r)) (qrec (fun _ => false) 0 F.prog fun l => m (.inl l)) := by
    funext l
    simp only [Function.comp_apply, dbas, dfr_qrec, qrec_dprog_inl]
  have h2 : F.dbas f (qrec (fun _ => false) 0 F.dprog m) ∘ Sum.inr =
      F.rbas fun r => m (.inr r) := by
    funext r
    rcases r with ⟨y, l⟩ | ⟨a, l⟩
    · rfl
    · simp only [Function.comp_apply, dbas, rbas, qrec_dprog_inr, qrec_rprog_a]
  rw [e, kprod_mapL, kprod_map, h1, h2]
  rfl

end Rounds

section Stage

/-- The rounds `|Y⟩` of distinct slots act on distinct qubits. -/
theorem yEmb_ne_yEmb {y y' : F.Y} (h : y ≠ y') (n n' : YQ) : F.yEmb y n ≠ F.yEmb y' n' := by
  rcases n with _ | n <;> rcases n' with _ | n' <;> simp [yEmb, F.sq_inj.eq_iff, h]

/-- The rounds `|A⟩` of distinct slots act on distinct qubits. -/
theorem aEmb_ne_aEmb {a a' : F.A} (h : a ≠ a') (n n' : AQ) : F.aEmb a n ≠ F.aEmb a' n' := by
  rcases n with _ | n <;> rcases n' with _ | n' <;> simp [aEmb, F.sq_inj.eq_iff, h]

/-- A round `|Y⟩` and a round `|A⟩` act on distinct qubits. -/
theorem yEmb_ne_aEmb (y : F.Y) (a : F.A) (n : YQ) (n' : AQ) : F.yEmb y n ≠ F.aEmb a n' := by
  rcases n with _ | n <;> rcases n' with _ | n' <;> simp [yEmb, aEmb, F.sq_inj.eq_iff]

/-- A round `|Y⟩` does not act on the old qubits that are not slots. -/
theorem yEmb_ne_inl (y : F.Y) (n : YQ) {q : F.Q} (hq : q ∉ Set.range F.sq) :
    F.yEmb y n ≠ .inl q := by
  rcases n with _ | n
  · exact fun h => hq ⟨_, Sum.inl_injective h⟩
  · exact Sum.inr_ne_inl

/-- A round `|A⟩` does not act on the old qubits that are not slots. -/
theorem aEmb_ne_inl (a : F.A) (n : AQ) {q : F.Q} (hq : q ∉ Set.range F.sq) :
    F.aEmb a n ≠ .inl q := by
  rcases n with _ | n
  · exact fun h => hq ⟨_, Sum.inl_injective h⟩
  · exact Sum.inr_ne_inl

variable (w : F.DY ⊕ F.DA → F2 → ℂ) (μ : F.RL → Bool)

/-- The Kraus operator of the round `|Y⟩` of the slot `y` on the branch `μ`. -/
noncomputable def kY (y : F.Y) : Matrix (YQ → F2) (YQ → F2) ℂ :=
  kprod yBas 0 yProg fun l => μ (.inl (y, l))

/-- The Kraus operator of the round `|A⟩` of the slot `a` on the branch `μ`. -/
noncomputable def kA (a : F.A) : Matrix (AQ → F2) (AQ → F2) ℂ :=
  kprod (aBas (qrec (fun _ => false) 0 aProg fun l => μ (.inr (a, l)))) 0 aProg
    fun l => μ (.inr (a, l))

/-- **The state of the round of a slot** once the rounds of `T` have acted. -/
noncomputable def cur (T : Finset F.S) : F.S → (F.DQ → F2) → ℂ
  | .inl y, σ => (if .inl y ∈ T then F.kY μ y *ᵥ yIn (fun i => w (.inl (.inl (y, i))))
      else yIn fun i => w (.inl (.inl (y, i)))) (σ ∘ F.yEmb y)
  | .inr a, σ => (if .inr a ∈ T then
      F.kA μ a *ᵥ aIn (fun i => w (.inr (a, i))) (fun i => w (.inl (.inr (a, i))))
      else aIn (fun i => w (.inr (a, i))) fun i => w (.inl (.inr (a, i)))) (σ ∘ F.aEmb a)

open Classical in
/-- The old qubits that are not slots hold `|0⟩`. -/
noncomputable def zInd (σ : F.DQ → F2) : ℂ :=
  if ∀ q, q ∉ Set.range F.sq → σ (.inl q) = 0 then 1 else 0

/-- The input after a round, on the configurations of the qubits after a round. -/
noncomputable def dInVec (σ : F.DQ → F2) : ℂ := F.distill.inVec w σ

/-- **The state once the rounds of the slots of `T` have acted.** -/
noncomputable def vSt (T : Finset F.S) (σ : F.DQ → F2) : ℂ :=
  (∏ s, F.cur w μ T s σ) * F.zInd σ

/-- The state of the round of a slot depends only on the qubits of that round. -/
theorem cur_extend {P : Type} {g : P → F.DQ} (T : Finset F.S) (t : F.S)
    (hy : ∀ y, t = .inl y → ∀ n p, F.yEmb y n ≠ g p)
    (ha : ∀ a, t = .inr a → ∀ n p, F.aEmb a n ≠ g p) (u : P → F2) (σ : F.DQ → F2) :
    F.cur w μ T t (Function.extend g u σ) = F.cur w μ T t σ := by
  rcases t with y | a
  · simp only [cur, comp_extend_of_ne (hy y rfl)]
  · simp only [cur, comp_extend_of_ne (ha a rfl)]

/-- The indicator of the old qubits that are not slots depends only on them. -/
theorem zInd_extend {P : Type} {g : P → F.DQ}
    (hg : ∀ p q, q ∉ Set.range F.sq → g p ≠ .inl q) (u : P → F2) (σ : F.DQ → F2) :
    F.zInd (Function.extend g u σ) = F.zInd σ := by
  have e : (∀ q, q ∉ Set.range F.sq → Function.extend g u σ (.inl q) = 0) ↔
      ∀ q, q ∉ Set.range F.sq → σ (.inl q) = 0 :=
    forall_congr' fun q => imp_congr_right fun hq => by
      rw [Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hg p q hq hp]
  simp only [zInd, e]

/-- **One round acts on its own qubits.** -/
theorem kprod_bprog_mulVec (T : Finset F.S) (s : F.S) (hs : s ∉ T) :
    kprod (F.rbas μ) 0 (F.bprog s) μ *ᵥ F.vSt w μ T = F.vSt w μ (insert s T) := by
  rcases s with y | a
  · rw [show kprod (F.rbas μ) 0 (F.bprog (.inl y)) μ = DistillTower.liftM (F.yEmb y) (F.kY μ y)
      from kprod_map (fun l => (.inl (y, l) : F.RL)) (F.yEmb y) (F.yEmb_injective y) _ _ _]
    exact liftM_mulVec_prod_fam (F.yEmb_injective y) _ (yIn fun i => w (.inl (.inl (y, i)))) _ _ _
      (.inl y)
      (fun σ => by simp only [cur, hs, ↓reduceIte])
      (fun σ => by simp only [cur, mem_insert_self, ↓reduceIte])
      (fun t ht => funext fun σ => by
        rcases t with y' | a' <;> simp only [cur, mem_insert, ht, false_or])
      (fun t ht u σ => F.cur_extend w μ T t
        (fun y' h n p => F.yEmb_ne_yEmb (fun e => ht (by rw [h, e])) n p)
        (fun a' _ n p => (F.yEmb_ne_aEmb y a' p n).symm) u σ)
      (fun u σ => F.zInd_extend (fun p _ hq => F.yEmb_ne_inl y p hq) u σ)
  · rw [show kprod (F.rbas μ) 0 (F.bprog (.inr a)) μ = DistillTower.liftM (F.aEmb a) (F.kA μ a)
      from kprod_map (fun l => (.inr (a, l) : F.RL)) (F.aEmb a) (F.aEmb_injective a) _ _ _]
    exact liftM_mulVec_prod_fam (F.aEmb_injective a) _
      (aIn (fun i => w (.inr (a, i))) fun i => w (.inl (.inr (a, i)))) _ _ _ (.inr a)
      (fun σ => by simp only [cur, hs, ↓reduceIte])
      (fun σ => by simp only [cur, mem_insert_self, ↓reduceIte])
      (fun t ht => funext fun σ => by
        rcases t with y' | a' <;> simp only [cur, mem_insert, ht, false_or])
      (fun t ht u σ => F.cur_extend w μ T t
        (fun y' _ n p => F.yEmb_ne_aEmb y' a n p)
        (fun a' h n p => F.aEmb_ne_aEmb (fun e => ht (by rw [h, e])) n p) u σ)
      (fun u σ => F.zInd_extend (fun p _ hq => F.aEmb_ne_inl a p hq) u σ)

/-- The rounds of a list of slots act one after the other. -/
theorem kprod_flatMap_mulVec : ∀ (bs : List F.S) (T : Finset F.S), bs.Nodup →
    (∀ s ∈ bs, s ∉ T) →
    kprod (F.rbas μ) 0 (bs.flatMap F.bprog) μ *ᵥ F.vSt w μ T = F.vSt w μ (T ∪ bs.toFinset)
  | [], T, _, _ => by simp [kprod]
  | s :: bs, T, hn, hT => by
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, kprod_append, ← Matrix.mulVec_mulVec,
      F.kprod_bprog_mulVec w μ T s (hT s List.mem_cons_self),
      kprod_flatMap_mulVec bs (insert s T) hn.2 fun t ht => by
        rw [mem_insert, not_or]
        exact ⟨fun h => hn.1 (h ▸ ht), hT t (List.mem_cons_of_mem _ ht)⟩,
      List.toFinset_cons, Finset.union_insert, Finset.insert_union]

/-- **All the rounds** act on their own qubits. -/
theorem kprod_rprog_mulVec :
    kprod (F.rbas μ) 0 F.rprog μ *ᵥ F.vSt w μ ∅ = F.vSt w μ univ := by
  rw [rprog, F.kprod_flatMap_mulVec w μ _ _ F.nodup_blocks fun _ _ => Finset.notMem_empty _,
    Finset.empty_union]
  congr 1
  exact Finset.eq_univ_iff_forall.mpr fun s => List.mem_toFinset.mpr (F.mem_blocks s)

/-- **The input after a round** is the state before the rounds act. -/
theorem inVec_distill : F.dInVec w = F.vSt w μ ∅ := by
  refine funext fun (σ : F.DQ → F2) => ?_
  by_cases hz : ∀ q, q ∉ Set.range F.dsq → σ q = 0
  · have h0 : ∀ q, σ (.inl q) = 0 := fun q => hz _ fun ⟨s, hs⟩ => by
      rcases s with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> simp [dsq] at hs
    have hcY : ∀ y i, σ (.inr (.inl (y, .inl i))) = 0 := fun y i => hz _ fun ⟨s, hs⟩ => by
      rcases s with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> simp [dsq] at hs
    have hcA : ∀ a i, σ (.inr (.inr (a, .inl i))) = 0 := fun a i => hz _ fun ⟨s, hs⟩ => by
      rcases s with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> simp [dsq] at hs
    refine (inVec_of_zero F.distill w σ hz).trans ?_
    change (∏ s : F.DY ⊕ F.DA, w s (σ (F.dsq s))) = _
    simp only [vSt, cur, zInd, Finset.notMem_empty, ↓reduceIte, yIn, aIn, Function.comp_apply,
      yEmb, aEmb, h0, hcY, hcA, Fintype.prod_sum_type, Fintype.prod_prod_type,
      Finset.prod_mul_distrib, dsq, and_self, implies_true, mul_one]
    ring
  · push Not at hz
    obtain ⟨q, hq, hσ⟩ := hz
    refine (inVec_of_ne F.distill w (q := q) hq hσ).trans ?_
    have hy : ∀ y, ¬ (σ (F.yEmb y none) = 0 ∧ ∀ i, σ (F.yEmb y (YQ.c i)) = 0) →
        F.cur w μ ∅ (.inl y) σ = 0 := fun y h => by
      simp only [cur, Finset.notMem_empty, ↓reduceIte, yIn, Function.comp_apply]
      rw [ite_eq_right h, mul_zero]
    have ha : ∀ a, ¬ (σ (F.aEmb a none) = 0 ∧ ∀ i, σ (F.aEmb a (AQ.c i)) = 0) →
        F.cur w μ ∅ (.inr a) σ = 0 := fun a h => by
      simp only [cur, Finset.notMem_empty, ↓reduceIte, aIn, Function.comp_apply]
      rw [ite_eq_right h, mul_zero]
    symm
    rcases q with q | (⟨y, i | i⟩ | ⟨a, i | i | i⟩)
    · by_cases hq' : q ∈ Set.range F.sq
      · obtain ⟨s, rfl⟩ := hq'
        refine mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ s) ?_) _
        rcases s with y | a
        · exact hy y fun h => hσ h.1
        · exact ha a fun h => hσ h.1
      · refine mul_eq_zero_of_right _ ?_
        simp only [zInd]
        exact ite_eq_right fun h => hσ (h q hq')
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ (.inl y))
        (hy y fun h => hσ (h.2 i))) _
    · exact absurd ⟨.inl (.inl (y, i)), rfl⟩ hq
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ (.inr a))
        (ha a fun h => hσ (h.2 i))) _
    · exact absurd ⟨.inr (a, i), rfl⟩ hq
    · exact absurd ⟨.inl (.inr (a, i)), rfl⟩ hq

variable (f : F.DY ⊕ F.DA → Bool)

/-- **The output of the round of a slot** on the branch `μ`. -/
noncomputable def rOut : F.S → F2 → ℂ
  | .inl y => (yblock_spec (fun i => w (.inl (.inl (y, i)))) (fun i => f (.inl (.inl (y, i))))
      fun l => μ (.inl (y, l))).choose
  | .inr a => (ablock_spec (fun i => w (.inr (a, i))) (fun i => w (.inl (.inr (a, i))))
      (fun i => f (.inr (a, i))) (fun i => f (.inl (.inr (a, i)))) fun l => μ (.inr (a, l))).choose

/-- The measured qubits of the round of a slot after the round. -/
noncomputable def rjunk :
    F.S → (F.Y × (Fin 7 ⊕ Fin 7) ⊕ F.A × (Fin 15 ⊕ Fin 15 ⊕ Fin 15) → F2) → ℂ
  | .inl y, τ => yOut (fun _ => 1) (qrec yBas 0 yProg fun l => μ (.inl (y, l)))
      fun n => n.elim 0 fun k => τ (.inl (y, k))
  | .inr a, τ => aOut (fun _ => 1) (qrec (fun _ => false) 0 aProg fun l => μ (.inr (a, l)))
      fun n => n.elim 0 fun k => τ (.inr (a, k))

/-- **The state of the round of a slot after it acts**: its output on the qubit of the slot,
its measured qubits elsewhere. -/
theorem cur_univ (s : F.S) (σ : F.DQ → F2) :
    F.cur w μ univ s σ = F.rOut w μ f s (σ (.inl (F.sq s))) * F.rjunk μ s (σ ∘ Sum.inr) := by
  rcases s with y | a
  · simp only [cur, mem_univ, ↓reduceIte, kY]
    rw [(yblock_spec (fun i => w (.inl (.inl (y, i)))) (fun i => f (.inl (.inl (y, i))))
      fun l => μ (.inl (y, l))).choose_spec.1]
    simp only [rOut, rjunk, yOut, one_mul, mul_assoc]
    rfl
  · simp only [cur, mem_univ, ↓reduceIte, kA]
    rw [(ablock_spec (fun i => w (.inr (a, i))) (fun i => w (.inl (.inr (a, i))))
      (fun i => f (.inr (a, i))) (fun i => f (.inl (.inr (a, i))))
      fun l => μ (.inr (a, l))).choose_spec.1]
    simp only [rOut, rjunk, aOut, one_mul, mul_assoc]
    rfl

/-- **The state after all the rounds**: the outputs of the rounds on the old qubits, the
measured qubits of the rounds elsewhere. -/
theorem vSt_univ (σ : F.DQ → F2) :
    F.vSt w μ univ σ = F.inVec (F.rOut w μ f) (σ ∘ Sum.inl) * ∏ s, F.rjunk μ s (σ ∘ Sum.inr) := by
  simp only [vSt, F.cur_univ w μ f, Finset.prod_mul_distrib, inVec, zInd, Function.comp_apply]
  ring

/-- **The rounds on the input after a round.** -/
theorem rprog_mulVec_inVec :
    kprod (F.rbas μ) 0 F.rprog μ *ᵥ F.dInVec w =
      fun σ => F.inVec (F.rOut w μ f) (σ ∘ Sum.inl) * ∏ s, F.rjunk μ s (σ ∘ Sum.inr) := by
  rw [F.inVec_distill w μ, F.kprod_rprog_mulVec w μ]
  funext σ
  exact F.vSt_univ w μ f σ

/-- **A branch after a round**: the rounds, then the old program on their outputs. -/
theorem sum_norm_dprog_mulVec (K : Matrix (F.Q → F2) (F.Q → F2) ℂ) :
    ∑ σ, ‖((DistillTower.liftM Sum.inl K * kprod (F.rbas μ) 0 F.rprog μ) *ᵥ F.dInVec w) σ‖ ^ 2 =
      (∑ σ, ‖(K *ᵥ F.inVec (F.rOut w μ f)) σ‖ ^ 2) * ∑ τ, ‖∏ s, F.rjunk μ s τ‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, F.rprog_mulVec_inVec w μ f,
    liftM_inl_mulVec K (F.inVec (F.rOut w μ f)) fun τ => ∏ s, F.rjunk μ s τ]
  exact sum_norm_sq_sum_type (K *ᵥ F.inVec (F.rOut w μ f)) fun τ => ∏ s, F.rjunk μ s τ

end Stage

section Law

/-- **The squared norms after all the rounds**, summed over the branches of the rounds, are
those of the input. -/
theorem sum_rounds (w : F.DY ⊕ F.DA → F2 → ℂ) (f : F.DY ⊕ F.DA → Bool) :
    ∑ μ : F.RL → Bool, (∑ σ, ‖F.inVec (F.rOut w μ f) σ‖ ^ 2) * ∑ τ, ‖∏ s, F.rjunk μ s τ‖ ^ 2 =
      ∑ σ, ‖F.dInVec w σ‖ ^ 2 :=
  calc _ = ∑ μ, ∑ σ, ‖(kprod (F.rbas μ) 0 F.rprog μ *ᵥ F.dInVec w) σ‖ ^ 2 :=
        Finset.sum_congr rfl fun μ _ => by
          rw [F.rprog_mulVec_inVec w μ f, ← sum_norm_sq_sum_type]
    _ = _ := sum_norm_kprod_mulVec_of_complete (fun r => F.drk (.inr r)) F.rbas F.rbas_causal
        _ F.rprog F.nodup_rprog F.complete_rprog F.sorted_rprog

/-- **The outcome distribution after a round**: on every branch `μ` of the rounds, the old
circuit on the outputs of the rounds with the frame bits of their records, times the squared
norm of the measured qubits of the rounds. -/
theorem lawOn_distill [DecidableEq Out] (f : F.DY ⊕ F.DA → Bool) (w : F.DY ⊕ F.DA → F2 → ℂ)
    (x : Out) : F.distill.lawOn f w x = ∑ μ : F.RL → Bool,
      F.lawOn (F.rfr f μ) (F.rOut w μ f) x * ∑ τ, ‖∏ s, F.rjunk μ s τ‖ ^ 2 := by
  refine (lawOn_eq F.distill f w x).trans ?_
  change ∑ m : F.DL → Bool, (if F.ro (F.dfr f (qrec (fun _ => false) 0 F.dprog m))
    (fun l => qrec (fun _ => false) 0 F.dprog m (.inl l)) = x then ∑ σ : F.DQ → F2,
      ‖(kprod (F.dbas f (qrec (fun _ => false) 0 F.dprog m)) 0 F.dprog m *ᵥ
        F.dInVec w) σ‖ ^ 2 else 0) = _
  simp only [dfr_qrec, qrec_dprog_inl, kprod_dprog, F.sum_norm_dprog_mulVec w (f := f)]
  rw [sum_sumArrow]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [lawOn_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
  rfl

/-- **A round with at most one bad input gives its magic state**, up to a scalar, with the
frame bit read from its record. -/
theorem exists_rOut_eq_smul (w : F.DY ⊕ F.DA → F2 → ℂ) (f : F.DY ⊕ F.DA → Bool)
    (μ : F.RL → Bool) {B' : Finset F.distill.S}
    (hw : ∀ s, s ∉ B' → w s = magZ (F.distill.kind s) (f s)) {s : F.S}
    (hs : s ∉ cellBad F.cells (fun _ => 1) B') :
    ∃ c : ℂ, F.rOut w μ f s = c • magZ (F.kind s) (F.rfr f μ s) := by
  have H : ∀ t ∈ B', ∀ t' ∈ B', F.par t = s → F.par t' = s → t = t' := by
    simp only [cellBad, mem_filter, mem_univ, true_and, not_lt] at hs
    intro t ht t' ht' h h'
    exact Finset.card_le_one.mp hs t (mem_inter.mpr ⟨ht, mem_filter.mpr ⟨mem_univ _, h⟩⟩) t'
      (mem_inter.mpr ⟨ht', mem_filter.mpr ⟨mem_univ _, h'⟩⟩)
  rcases s with y | a
  · refine (yblock_spec (fun i => w (.inl (.inl (y, i)))) (fun i => f (.inl (.inl (y, i))))
      fun l => μ (.inl (y, l))).choose_spec.2 ?_
    by_cases hb : ∃ i, (.inl (.inl (y, i)) : F.distill.S) ∈ B'
    · obtain ⟨i₀, hi₀⟩ := hb
      exact ⟨i₀, fun i hi => hw _ fun hm => hi (congrArg Prod.snd
        (Sum.inl_injective (Sum.inl_injective (H _ hm _ hi₀ rfl rfl))))⟩
    · exact ⟨0, fun i _ => hw _ fun hm => hb ⟨i, hm⟩⟩
  · refine (ablock_spec (fun i => w (.inr (a, i))) (fun i => w (.inl (.inr (a, i))))
      (fun i => f (.inr (a, i))) (fun i => f (.inl (.inr (a, i))))
      fun l => μ (.inr (a, l))).choose_spec.2 ?_
    by_cases hb : ∃ i, (.inr (a, i) : F.distill.S) ∈ B' ∨ (.inl (.inr (a, i)) : F.distill.S) ∈ B'
    · obtain ⟨i₀, hi₀⟩ := hb
      have key : ∀ i, (.inr (a, i) : F.distill.S) ∈ B' ∨ (.inl (.inr (a, i)) : F.distill.S) ∈ B' →
          i = i₀ := by
        rintro i (hm | hm) <;> rcases hi₀ with h0 | h0
        · exact congrArg Prod.snd (Sum.inr_injective (H _ hm _ h0 rfl rfl))
        · exact absurd (H _ hm _ h0 rfl rfl) Sum.inr_ne_inl
        · exact absurd (H _ hm _ h0 rfl rfl) Sum.inl_ne_inr
        · exact congrArg Prod.snd (Sum.inr_injective (Sum.inl_injective (H _ hm _ h0 rfl rfl)))
      exact ⟨i₀, fun i hi => ⟨hw _ fun hm => hi (key i (.inl hm)),
        hw _ fun hm => hi (key i (.inr hm))⟩⟩
    · exact ⟨0, fun i _ => ⟨hw _ fun hm => hb ⟨i, .inl hm⟩, hw _ fun hm => hb ⟨i, .inr hm⟩⟩⟩

end Law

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

/-- **One round of distillation** (Gottesman, Section 13.4). If the circuit tolerates the sets
of bad slots of `𝔅`, then the circuit with one round of distillation tolerates every set `B'`
of bad inputs such that the rounds with more than one bad input form a set of `𝔅`: a round
with at most one bad input gives its magic state with the frame bit of its record, and the
rounds preserve the norm summed over their branches. -/
theorem Tol.distill [DecidableEq Out] {F : FCirc Out} {𝔅 : Finset F.S → Prop} {P : Out → ℝ}
    (h : F.Tol 𝔅 P) :
    F.distill.Tol (fun B' => 𝔅 (cellBad F.cells (fun _ => 1) B')) P := by
  intro B' hB' f w hw x
  refine (F.lawOn_distill f w x).trans ?_
  have hμ : ∀ μ, F.lawOn (F.rfr f μ) (F.rOut w μ f) x =
      P x * ∑ σ, ‖F.inVec (F.rOut w μ f) σ‖ ^ 2 := fun μ =>
    h.lawOn_of_smul hB' _ _ (fun s hs => F.exists_rOut_eq_smul w f μ hw hs) x
  simp only [hμ, mul_assoc, ← Finset.mul_sum]
  rw [F.sum_rounds w f]
  rfl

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
