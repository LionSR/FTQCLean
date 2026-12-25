/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedChannel
import FTQCLean.FT.AharonovBenOr.Foundation.BadRectangles
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# Substitution in networks of channels

Finite circuits of Kraus channels with their fault paths, typed ports, and substitution of a recipe
at every gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

/-!
## Typed ports and products for the level reduction

A wire carries one letter of a fixed finite alphabet. A parallel
interface is a disjoint sum of wire names. A physical block replaces
one wire by a product of wire names. Bijections only regroup or
rename the same wires.
-/

section

structure Ports where
  Carrier : Type
  [finite : Fintype Carrier]
  [decidable : DecidableEq Carrier]

attribute [instance] Ports.finite Ports.decidable

instance : CoeSort Ports Type := ⟨Ports.Carrier⟩

def Ports.of (T : Type) [Fintype T] [DecidableEq T] : Ports := ⟨T⟩

def side (A B : Ports) : Ports := .of (A ⊕ B)

def grid (A B : Ports) : Ports := .of (A × B)

def words (A Q : Ports) : Ports := .of (A → Q)

abbrev Wire (A Q : Ports) := A → Q

abbrev Mat (A B : Ports) := Matrix A B ℂ

abbrev Act (Q B A : Ports) := Matrix (Wire B Q) (Wire A Q) ℂ

abbrev Space (Q B A : Ports) := Submodule ℂ (Act Q B A)

abbrev Device (Q A B : Ports) := KrausFamily (Wire A Q) (Wire B Q)

variable {A B C D E F Q X Y Z : Ports}

def split (A B Q : Ports) : Wire (side A B) Q ≃ (Wire A Q × Wire B Q) where
  toFun w := (fun i => w (.inl i), fun j => w (.inr j))
  invFun v := Sum.elim v.1 v.2
  left_inv _ := by funext i; cases i <;> rfl
  right_inv _ := rfl

def collect (A S Q : Ports) : Wire (grid A S) Q ≃ Wire A (words S Q) where
  toFun w i j := w (i, j)
  invFun v x := v x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl

def move (Q : Ports) (e : B ≃ A) : Wire B Q ≃ Wire A Q where
  toFun w i := w (e.symm i)
  invFun v j := v (e j)
  left_inv _ := by funext; simp
  right_inv _ := by funext; simp

/-- Lift a family of wire operators, allowing a change of alphabet. -/
def bank (L : A → Mat Q X) : Matrix (Wire A Q) (Wire A X) ℂ := Matrix.piKron L

theorem bank_mul (L : A → Mat Q X) (R : A → Mat X Y) :
    bank L * bank R = bank (fun i => L i * R i) :=
  Matrix.piKron_mul L R

theorem bank_one : bank (fun _ : A => (1 : Mat Q Q)) = 1 :=
  Matrix.piKron_one

theorem bank_scalar (c : A → ℂ) :
    bank (fun i => c i • (1 : Mat Q Q)) = (∏ i, c i) • (1 : Act Q A A) := by
  conv_rhs => rw [← bank_one]
  ext
  simp only [bank, Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib]

/-- A tensor product in the actual disjoint-sum wire basis. -/
def beside (T : Matrix (Wire B Q) (Wire A X) ℂ)
    (U : Matrix (Wire D Q) (Wire C X) ℂ) :
    Matrix (Wire (side B D) Q) (Wire (side A C) X) ℂ :=
  (T ⊗ₖ U).submatrix (split B D Q) (split A C X)

theorem beside_mul (T : Matrix (Wire B Q) (Wire A X) ℂ)
    (U : Matrix (Wire D Q) (Wire C X) ℂ) (V : Matrix (Wire A X) (Wire E Y) ℂ)
    (W : Matrix (Wire C X) (Wire F Y) ℂ) :
    beside T U * beside V W = beside (T * V) (U * W) := by
  rw [beside, beside, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  rfl

theorem bank_side (L : side A B → Mat Q X) :
    bank L = beside (bank (fun i : A => L (.inl i))) (bank (fun j : B => L (.inr j))) := by
  ext x y
  exact Fintype.prod_sum_type (fun i : A ⊕ B => L i (x i) (y i))

theorem beside_bank (L : A → Mat Q X) (R : B → Mat Q X) :
    beside (bank L) (bank R) = bank (A := side A B) (Sum.elim L R) :=
  (bank_side (A := A) (B := B) (Sum.elim L R)).symm

def rename (e : D ≃ B) (d : C ≃ A) (T : Matrix (Wire B Q) (Wire A X) ℂ) :
    Matrix (Wire D Q) (Wire C X) ℂ :=
  T.submatrix (move Q e) (move X d)

theorem rename_mul (e : D ≃ B) (d : C ≃ A) (g : F ≃ E)
    (T : Matrix (Wire B Q) (Wire A X) ℂ) (U : Matrix (Wire A X) (Wire E Y) ℂ) :
    rename e d T * rename d g U = rename e g (T * U) :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

theorem rename_bank (e : B ≃ A) (L : A → Mat Q X) :
    rename e e (bank L) = bank (fun i => L (e i)) := by
  ext x y
  rw [rename, Matrix.submatrix_apply, bank, Matrix.piKron_apply, ← Equiv.prod_comp e]
  simp only [move, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rfl

/-!
## Checking a linear map on spanning sets
-/

variable {I J K : Type}

theorem mul_mem_of_span [Fintype J] {s : Set (Matrix I J ℂ)} {t : Set (Matrix J K ℂ)}
    {W : Submodule ℂ (Matrix I K ℂ)} (h : ∀ M N, M ∈ s → N ∈ t → M * N ∈ W)
    {M : Matrix I J ℂ} {N : Matrix J K ℂ} (hm : M ∈ Submodule.span ℂ s)
    (hn : N ∈ Submodule.span ℂ t) : M * N ∈ W := by
  refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W) h
    ?_ ?_ ?_ ?_ ?_ ?_ hm hn
  · simp
  · simp
  · intro a d e _ _ _ ha hd
    rw [Matrix.add_mul]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [Matrix.mul_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [Matrix.smul_mul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [Matrix.mul_smul]
    exact W.smul_mem c h

theorem beside_mem_of_span {s : Set (Matrix (Wire B Q) (Wire A X) ℂ)}
    {t : Set (Matrix (Wire D Q) (Wire C X) ℂ)}
    {W : Submodule ℂ (Matrix (Wire (side B D) Q) (Wire (side A C) X) ℂ)}
    (h : ∀ M N, M ∈ s → N ∈ t → beside M N ∈ W) {M : Matrix (Wire B Q) (Wire A X) ℂ}
    {N : Matrix (Wire D Q) (Wire C X) ℂ} (hm : M ∈ Submodule.span ℂ s)
    (hn : N ∈ Submodule.span ℂ t) : beside M N ∈ W := by
  refine Submodule.span_induction₂ (p := fun m n _ _ => beside m n ∈ W) h
    ?_ ?_ ?_ ?_ ?_ ?_ hm hn
  · intro x _
    simp [beside]
  · intro x _
    simp [beside]
  · intro a d e _ _ _ ha hd
    rw [beside, Matrix.add_kronecker, Matrix.submatrix_add]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [beside, Matrix.kronecker_add, Matrix.submatrix_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [beside, Matrix.smul_kronecker, Matrix.submatrix_smul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [beside, Matrix.kronecker_smul, Matrix.submatrix_smul]
    exact W.smul_mem c h

theorem rename_mem_of_span {e : D ≃ B} {d : C ≃ A} {s : Set (Matrix (Wire B Q) (Wire A X) ℂ)}
    {W : Submodule ℂ (Matrix (Wire D Q) (Wire C X) ℂ)} (h : ∀ M ∈ s, rename e d M ∈ W)
    {M : Matrix (Wire B Q) (Wire A X) ℂ} (hm : M ∈ Submodule.span ℂ s) : rename e d M ∈ W := by
  refine Submodule.span_induction (p := fun m _ => rename e d m ∈ W) h ?_ ?_ ?_ hm
  · exact W.zero_mem
  · exact fun _ _ _ _ hm hn => W.add_mem hm hn
  · exact fun c _ _ hm => W.smul_mem c hm

end

section

variable {A B C D E F Q X Y Z : Ports}

/-!
## Which side of a cut pays for a broken wire?

At a good junction the two wire factors multiply to a scalar identity.
At a junction incident to one or two bad rectangles the whole matrix
is absorbed by an already bad side. In particular two adjacent bad
vertices do not require a third vertex or a fresh random event.
-/

structure Boundary (Q X : Ports) where
  read : Mat Q X → Prop
  write : Mat X Q → Prop
  pair : ∀ {L T}, read L → write T → ∃ a : ℂ, L * T = a • (1 : Mat Q Q)

/-- The exceptional positions are actual endpoint wires of bad vertices. -/
def Allows {M : Type} (P : M → Prop) (α : A → Bool) (L : A → M) : Prop :=
  ∀ i, α i = false → P (L i)

def Scalar (T : Mat Q Q) : Prop := ∃ c : ℂ, T = c • (1 : Mat Q Q)

def Clean (A : Ports) : A → Bool := fun _ => false

def Broken (A : Ports) : A → Bool := fun _ => true

theorem Allows.clean {M : Type} {P : M → Prop} {L : A → M}
    (h : ∀ i, P (L i)) : Allows P (Clean A) L := fun i _ => h i

theorem Allows.broken {M : Type} (P : M → Prop) (L : A → M) : Allows P (Broken A) L :=
  fun _ h => by cases h

theorem Allows.side {M : Type} {P : M → Prop} {L : A → M} {R : B → M}
    {α : A → Bool} {β : B → Bool} (h : Allows P α L) (k : Allows P β R) :
    Allows (A := side A B) P (Sum.elim α β) (Sum.elim L R) := by
  rintro (i | j)
  · exact h i
  · exact k j

theorem Allows.relabel {M : Type} {P : M → Prop} {L : A → M}
    {α : A → Bool} (h : Allows P α L) (e : B ≃ A) : Allows P (α ∘ e) (L ∘ e) :=
  fun i => h (e i)

theorem scalar_bank {L : A → Mat Q Q} (h : Allows Scalar (Clean A) L) :
    ∃ c : ℂ, bank L = c • (1 : Act Q A A) := by
  choose c hc using fun i => h i rfl
  rw [show L = _ from funext hc, bank_scalar]
  exact ⟨_, rfl⟩

theorem Boundary.split_wire (b : Boundary Q X) {L : Mat Q X} {T : Mat X Q} {u v : Bool}
    (hl : u = false → b.read L) (ht : v = false → b.write T) :
    ∃ M N : Mat Q Q, (u = false → Scalar M) ∧ (v = false → Scalar N) ∧ L * T = M * N := by
  have ho : Scalar (1 : Mat Q Q) := ⟨1, (one_smul _ _).symm⟩
  cases u with
  | true => exact ⟨_, 1, (fun h => by cases h), fun _ => ho, (Matrix.mul_one _).symm⟩
  | false =>
    cases v with
    | true => exact ⟨1, _, fun _ => ho, (fun h => by cases h), (Matrix.one_mul _).symm⟩
    | false =>
      exact ⟨_, 1, fun _ => b.pair (hl rfl) (ht rfl), fun _ => ho, (Matrix.mul_one _).symm⟩

theorem Boundary.splice (b : Boundary Q X) {L : A → Mat Q X} {T : A → Mat X Q}
    {α β : A → Bool} (hl : Allows b.read α L) (ht : Allows b.write β T) :
    ∃ M N : A → Mat Q Q, Allows Scalar α M ∧ Allows Scalar β N ∧
      bank L * bank T = bank M * bank N := by
  choose M N hm hn he using fun i => b.split_wire (hl i) (ht i)
  refine ⟨M, N, hm, hn, ?_⟩
  rw [bank_mul, bank_mul, funext he]

def LeftClosed (U : Space Q B A) (β : B → Bool) : Prop :=
  ∀ {T : Act Q B A}, T ∈ U → ∀ {L : B → Mat Q Q}, Allows Scalar β L → bank L * T ∈ U

def RightClosed (U : Space Q B A) (α : A → Bool) : Prop :=
  ∀ {T : Act Q B A}, T ∈ U → ∀ {L : A → Mat Q Q}, Allows Scalar α L → T * bank L ∈ U

theorem left_clean (U : Space Q B A) : LeftClosed U (Clean B) := by
  intro T ht L hl
  obtain ⟨c, hc⟩ := scalar_bank hl
  rw [hc, Matrix.smul_mul, Matrix.one_mul]
  exact U.smul_mem _ ht

theorem right_clean (U : Space Q B A) : RightClosed U (Clean A) := by
  intro T ht L hl
  obtain ⟨c, hc⟩ := scalar_bank hl
  rw [hc, Matrix.mul_smul, Matrix.mul_one]
  exact U.smul_mem _ ht

/-- The span permits entanglement between residual errors on different
output wires and coherence between environment histories. -/
def Boundary.through (b : Boundary Q X) (α : A → Bool) (β : B → Bool)
    (U : Space Q B A) : Space X B A :=
  Submodule.span ℂ {T | ∃ (L : A → Mat Q X) (R : B → Mat X Q) (G : Act Q B A),
    Allows b.read α L ∧ Allows b.write β R ∧ G ∈ U ∧ T = bank R * G * bank L}

theorem Boundary.factor (b : Boundary Q X) {α : A → Bool} {β : B → Bool}
    {U : Space Q B A} {L : A → Mat Q X} {R : B → Mat X Q} {G : Act Q B A}
    (hl : Allows b.read α L) (hr : Allows b.write β R) (hg : G ∈ U) :
    bank R * G * bank L ∈ b.through α β U :=
  Submodule.subset_span ⟨_, _, _, hl, hr, hg, rfl⟩

/-- A local induction invariant. The two masks are internal to the
proof and need not be guessed by the circuit user. -/
structure Fits (b : Boundary Q X) (U : Space Q B A) (V : Space X B A) where
  input : A → Bool
  output : B → Bool
  before : RightClosed U input
  after : LeftClosed U output
  inside : V ≤ b.through input output U

/-!
## Substitution commutes with changes of wire names

Only bijections of the original ports are allowed here. An idle
physical location is still a vertex in the network.
-/

section

section Layout

variable {I J K L : Type}

def rebase (e : K ≃ I) (d : L ≃ J) : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ where
  toFun T := T.submatrix e d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def layout (e : K ≃ I) (d : L ≃ J) (U : Submodule ℂ (Matrix I J ℂ)) :
    Submodule ℂ (Matrix K L ℂ) := U.map (rebase e d)

theorem layout_mem (e : K ≃ I) (d : L ≃ J) {U : Submodule ℂ (Matrix I J ℂ)}
    {M : Matrix I J ℂ} (h : M ∈ U) : M.submatrix e d ∈ layout e d U :=
  ⟨M, h, rfl⟩

theorem layout_iff {e : K ≃ I} {d : L ≃ J} {U : Submodule ℂ (Matrix I J ℂ)}
    {M : Matrix K L ℂ} : M ∈ layout e d U ↔ M.submatrix e.symm d.symm ∈ U := by
  constructor
  · rintro ⟨T, ht, rfl⟩
    have hh : ((rebase e d) T).submatrix e.symm d.symm = T := by
      ext x y
      change T (e (e.symm x)) (d (d.symm y)) = _
      simp
    rwa [hh]
  · intro h
    refine ⟨_, h, ?_⟩
    ext x y
    change M (e.symm (e x)) (d.symm (d y)) = _
    simp

end Layout

def route (e : D ≃ B) (d : C ≃ A) (U : Space Q B A) : Space Q D C :=
  layout (move Q e) (move Q d) U

theorem route_mem (e : D ≃ B) (d : C ≃ A) {U : Space Q B A} {M : Act Q B A}
    (hm : M ∈ U) : rename e d M ∈ route e d U :=
  layout_mem _ _ hm

theorem Allows.reverse {M : Type} {P : M → Prop} {L : C → M} {α : A → Bool}
    {d : C ≃ A} (h : Allows P (α ∘ d) L) : Allows P α (L ∘ d.symm) := by
  intro i hi
  exact h _ (by simpa using hi)

theorem reverse_bank (d : C ≃ A) (L : C → Mat Q Q) :
    bank L = rename d d (bank (L ∘ d.symm)) := by
  rw [rename_bank]
  simp

variable {U : Space Q B A} {S : Space X B A} {b : Boundary Q X}

theorem right_route (e : D ≃ B) (d : C ≃ A) {α : A → Bool}
    (h : RightClosed U α) : RightClosed (route e d U) (α ∘ d) := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change rename e d M * bank L ∈ _
  rw [reverse_bank d L, rename_mul]
  exact route_mem e d (h hm hl.reverse)

theorem left_route (e : D ≃ B) (d : C ≃ A) {β : B → Bool}
    (h : LeftClosed U β) : LeftClosed (route e d U) (β ∘ e) := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change bank L * rename e d M ∈ _
  rw [reverse_bank e L, rename_mul]
  exact route_mem e d (h hm hl.reverse)

theorem Fits.route_mem (u : Fits b U S) (e : D ≃ B) (d : C ≃ A)
    {M : Act X B A} (hm : M ∈ S) :
    rename e d M ∈ b.through (u.input ∘ d) (u.output ∘ e) (route e d U) := by
  refine rename_mem_of_span ?_ (u.inside hm)
  rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
  rw [← rename_mul e d d, ← rename_mul e e d, rename_bank, rename_bank]
  exact b.factor (hl.relabel d) (hr.relabel e) (Network.route_mem e d hg)

def Fits.reroute (u : Fits b U S) (e : D ≃ B) (d : C ≃ A) :
    Fits b (route e d U) (route e d S) where
  input := u.input ∘ d
  output := u.output ∘ e
  before := right_route e d u.before
  after := left_route e d u.after
  inside := by
    rintro _ ⟨M, hm, rfl⟩
    exact u.route_mem e d hm

end

/-!
## Serial substitution without a clean boundary assumption

The intermediate wire matrices can come from arbitrary joint
replacements on both sides. The proof splits their product on the
already marked endpoints and retains the same two fault masks.
-/

section

def serial (V : Space Q C B) (U : Space Q B A) : Space Q C A :=
  Submodule.span ℂ {T | ∃ M ∈ V, ∃ N ∈ U, T = M * N}

theorem serial_mem {V : Space Q C B} {U : Space Q B A}
    {M : Act Q C B} {N : Act Q B A} (hm : M ∈ V) (hn : N ∈ U) :
    M * N ∈ serial V U :=
  Submodule.subset_span ⟨M, hm, N, hn, rfl⟩

theorem right_serial {V : Space Q C B} {U : Space Q B A} {α : A → Bool}
    (h : RightClosed U α) : RightClosed (serial V U) α := by
  intro T ht L hl
  refine Submodule.span_induction (p := fun M _ => M * bank L ∈ serial V U) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [Matrix.mul_assoc]
    exact serial_mem hm (h hn hl)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact (serial V U).add_mem hm hn
  · intro c M _ hm
    rw [Matrix.smul_mul]
    exact (serial V U).smul_mem c hm

theorem left_serial {V : Space Q C B} {U : Space Q B A} {β : C → Bool}
    (h : LeftClosed V β) : LeftClosed (serial V U) β := by
  intro T ht L hl
  refine Submodule.span_induction (p := fun M _ => bank L * M ∈ serial V U) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [← Matrix.mul_assoc]
    exact serial_mem (h hm hl) hn
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact (serial V U).add_mem hm hn
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact (serial V U).smul_mem c hm

variable {b : Boundary Q X} {U : Space Q B A} {V : Space Q C B}
    {S : Space X B A} {T : Space X C B}

theorem Fits.join (v : Fits b V T) (u : Fits b U S)
    {M : Act X C B} {N : Act X B A} (hm : M ∈ T) (hn : N ∈ S) :
    M * N ∈ b.through u.input v.output (serial V U) := by
  refine mul_mem_of_span ?_ (v.inside hm) (u.inside hn)
  rintro _ _ ⟨D, E, G, hd, he, hg, rfl⟩ ⟨L, R, H, hl, hr, hh, rfl⟩
  obtain ⟨m, n, hm', hn', hw⟩ := b.splice hd hr
  have hc := b.factor hl he (serial_mem (v.before hg hm') (u.after hh hn'))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (bank D) (bank R), hw]
  simpa only [Matrix.mul_assoc] using hc

def Fits.compose (v : Fits b V T) (u : Fits b U S) : Fits b (serial V U) (serial T S) where
  input := u.input
  output := v.output
  before := right_serial u.before
  after := left_serial v.after
  inside := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact v.join u hm hn

end

/-!
## Parallel substitution with separate live wire sets

The tensor law is conditional on one fixed physical history.
The choice of replacements in one region may depend on the same
global fault draw as those in the other.
-/

section

def parallel (U : Space Q B A) (V : Space Q D C) : Space Q (side B D) (side A C) :=
  Submodule.span ℂ {T | ∃ M ∈ U, ∃ N ∈ V, T = beside M N}

variable {b : Boundary Q X} {U : Space Q B A} {V : Space Q D C}
    {S : Space X B A} {T : Space X D C}

theorem parallel_mem {M : Act Q B A} {N : Act Q D C} (hm : M ∈ U) (hn : N ∈ V) :
    beside M N ∈ parallel U V :=
  Submodule.subset_span ⟨M, hm, N, hn, rfl⟩

theorem right_parallel {α : A → Bool} {γ : C → Bool}
    (h : RightClosed U α) (k : RightClosed V γ) :
    RightClosed (parallel U V) (Sum.elim α γ) := by
  intro M hm L hl
  refine Submodule.span_induction (p := fun N _ => N * bank L ∈ parallel U V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [bank_side, beside_mul]
    exact parallel_mem (h hm fun i => hl (.inl i)) (k hn fun i => hl (.inr i))
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact (parallel U V).add_mem hm hn
  · intro c M _ hm
    rw [Matrix.smul_mul]
    exact (parallel U V).smul_mem c hm

theorem left_parallel {β : B → Bool} {δ : D → Bool}
    (h : LeftClosed U β) (k : LeftClosed V δ) :
    LeftClosed (parallel U V) (Sum.elim β δ) := by
  intro M hm L hl
  refine Submodule.span_induction (p := fun N _ => bank L * N ∈ parallel U V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [bank_side, beside_mul]
    exact parallel_mem (h hm fun i => hl (.inl i)) (k hn fun i => hl (.inr i))
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact (parallel U V).add_mem hm hn
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact (parallel U V).smul_mem c hm

theorem Fits.tensor_mem (u : Fits b U S) (v : Fits b V T)
    {M : Act X B A} {N : Act X D C} (hm : M ∈ S) (hn : N ∈ T) :
    beside M N ∈ b.through (Sum.elim u.input v.input) (Sum.elim u.output v.output)
      (parallel U V) := by
  refine beside_mem_of_span ?_ (u.inside hm) (v.inside hn)
  rintro _ _ ⟨D, E, G, hd, he, hg, rfl⟩ ⟨L, R, H, hl, hr, hh, rfl⟩
  rw [← beside_mul, ← beside_mul, beside_bank, beside_bank]
  exact b.factor (hd.side hl) (he.side hr) (parallel_mem hg hh)

def Fits.tensor (u : Fits b U S) (v : Fits b V T) :
    Fits b (parallel U V) (parallel S T) where
  input := Sum.elim u.input v.input
  output := Sum.elim u.output v.output
  before := right_parallel u.before v.before
  after := left_parallel u.after v.after
  inside := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact u.tensor_mem v hm hn

end

/-!
## Endpoints of a simulated network

A nonsparse child can implement an arbitrary joint operator on its
own ports. The matrix units prove the full-space case, without any
factorization assumption on the fault. At the two external ends we
can strip comparison maps even next to a bad vertex.
-/

section

theorem bank_single (x : Wire A Q) (y : Wire A X) :
    bank (fun i => Matrix.single (x i) (y i) (1 : ℂ)) = Matrix.single x y (1 : ℂ) := by
  ext u v
  simp only [bank, Matrix.piKron_apply, Matrix.single_apply, Fintype.prod_boole,
    forall_and, ← funext_iff]

theorem Boundary.broken (b : Boundary Q X) (q : Q) (V : Space X B A) :
    V ≤ b.through (Broken A) (Broken B) ⊤ := by
  intro T _
  rw [Matrix.matrix_eq_sum_single T]
  refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun x _ => ?_
  let i : Wire A Q := fun _ => q
  let j : Wire B Q := fun _ => q
  have h := b.factor (U := ⊤)
    (Allows.broken _ (fun t => Matrix.single (i t) (x t) (1 : ℂ)))
    (Allows.broken _ (fun t => Matrix.single (y t) (j t) (1 : ℂ)))
    (Submodule.mem_top : Matrix.single j i (T y x) ∈ (⊤ : Space Q B A))
  rwa [bank_single, bank_single, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
    one_mul, mul_one] at h

def Fits.bad (b : Boundary Q X) (q : Q) (V : Space X B A) : Fits b ⊤ V where
  input := Broken A
  output := Broken B
  before := by intro _ _ _ _; exact Submodule.mem_top
  after := by intro _ _ _ _; exact Submodule.mem_top
  inside := b.broken q V

def Fits.good {b : Boundary Q X} {U : Space Q B A} {V : Space X B A}
    (h : V ≤ b.through (Clean A) (Clean B) U) : Fits b U V :=
  ⟨_, _, right_clean U, left_clean U, h⟩

variable {b : Boundary Q X} {U : Space Q B A} {V : Space X B A}

theorem Fits.remove (h : Fits b U V) {L : B → Mat Q X} {R : A → Mat X Q}
    (hl : ∀ j, b.read (L j)) (hr : ∀ i, b.write (R i)) {T : Act X B A} (ht : T ∈ V) :
    bank L * T * bank R ∈ U := by
  refine Submodule.span_induction (p := fun S _ => bank L * S * bank R ∈ U) ?_ ?_ ?_ ?_
    (h.inside ht)
  · rintro _ ⟨D, E, G, hd, he, hg, rfl⟩
    obtain ⟨a, m, ha, hm, hom⟩ := b.splice (Allows.clean hl) he
    obtain ⟨n, c, hn, hc, him⟩ := b.splice hd (Allows.clean hr)
    obtain ⟨x, hx⟩ := scalar_bank ha
    obtain ⟨y, hy⟩ := scalar_bank hc
    have hm' := h.before (h.after hg hm) hn
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hom, Matrix.mul_assoc _ (bank D),
      him, hx, hy, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact U.smul_mem _ (U.smul_mem _ hm')
  · simp
  · intro S T _ _ hs ht
    rw [Matrix.mul_add, Matrix.add_mul]
    exact U.add_mem hs ht
  · intro c T _ ht
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact U.smul_mem _ ht

end

/-!
## Finite Kraus circuits and their fault paths

Vertices can load or discard wires, carry multiple input and
output wires, and have private Kraus indices. There is no implicit
identity vertex. A delay on a live wire must appear in the schedule.
A replacement may be chosen by inspecting the entire physical record.
-/

section

structure Alphabet (Q : Ports) where
  Symbol : Type
  input : Symbol → Ports
  output : Symbol → Ports
  gate : ∀ g, Device Q (input g) (output g)
  complete : ∀ g, (gate g).IsTP

inductive Net (G : Alphabet Q) (J : Type) : Ports → Ports → Type 1
  | gate (j : J) (g : G.Symbol) : Net G J (G.input g) (G.output g)
  | thenDo {A B C : Ports} (u : Net G J A B) (v : Net G J B C) : Net G J A C
  | both {A B C D : Ports} (u : Net G J A B) (v : Net G J C D) :
      Net G J (side A C) (side B D)
  | wires {A B C D : Ports} (u : Net G J A B) (d : C ≃ A) (e : D ≃ B) : Net G J C D

variable {G : Alphabet Q} {J K : Type}

structure Hardware (G : Alphabet Q) (J : Type) where
  replace : J → ∀ g, Device Q (G.input g) (G.output g)
  complete : ∀ j g, (replace j g).IsTP

def Alphabet.intact (G : Alphabet Q) (J : Type) : Hardware G J :=
  ⟨fun _ => G.gate, fun _ => G.complete⟩

def tensorDevice (L : Device Q A B) (R : Device Q C D) : Device Q (side A C) (side B D) :=
  (L.prod R).reindex (split A C Q) (split B D Q)

def alphabetSpace (G : Alphabet Q) (g : G.Symbol) : Space Q (G.output g) (G.input g) :=
  Submodule.span ℂ (Set.range (G.gate g).op)

namespace Net

def run (h : J → Bool) (d : Hardware G J) : {A B : Ports} → Net G J A B → Device Q A B
  | _, _, .gate j g => if h j then d.replace j g else G.gate g
  | _, _, .thenDo u v => (v.run h d).comp (u.run h d)
  | _, _, .both u v => tensorDevice (u.run h d) (v.run h d)
  | _, _, .wires u i o => (u.run h d).reindex (move Q i) (move Q o)

/-- The only enlarged factors are the specified vertices. A marked
vertex spans all operators on precisely its own ports. -/
def path (h : J → Bool) : {A B : Ports} → Net G J A B → Space Q B A
  | _, _, .gate j g => if h j then ⊤ else alphabetSpace G g
  | _, _, .thenDo u v => serial (v.path h) (u.path h)
  | _, _, .both u v => parallel (u.path h) (v.path h)
  | _, _, .wires u i o => route o i (u.path h)

theorem run_tp (h : J → Bool) (d : Hardware G J) (c : Net G J A B) : (c.run h d).IsTP := by
  induction c with
  | gate j g =>
    rw [run]
    split
    · exact d.complete j g
    exact G.complete g
  | thenDo u v hu hv => exact hv.comp hu
  | both u v hu hv => exact (hu.prod hv).reindex _ _
  | wires u i o hu => exact hu.reindex _ _

theorem run_mem (h : J → Bool) (d : Hardware G J) (c : Net G J A B) :
    ∀ i, (c.run h d).op i ∈ c.path h := by
  induction c with
  | gate j g =>
    have hgate (a : Bool) :
        let T := if a then d.replace j g else G.gate g
        ∀ i, T.op i ∈ (if a then ⊤ else alphabetSpace G g) := by
      cases a with
      | false => exact fun i => Submodule.subset_span ⟨i, rfl⟩
      | true => exact fun _ => Submodule.mem_top
    exact hgate (h j)
  | thenDo u v hu hv => exact fun i => serial_mem (hv i.1) (hu i.2)
  | both u v hu hv => exact fun i => parallel_mem (hu i.1) (hv i.2)
  | wires u i o hu => exact fun j => route_mem o i (hu j)

/-- Transport location names without changing any ports. -/
def index (f : J → K) : {A B : Ports} → Net G J A B → Net G K A B
  | _, _, .gate j g => .gate (f j) g
  | _, _, .thenDo u v => .thenDo (u.index f) (v.index f)
  | _, _, .both u v => .both (u.index f) (v.index f)
  | _, _, .wires u i o => .wires (u.index f) i o

theorem path_index (f : J → K) (h : K → Bool) (c : Net G J A B) :
    (c.index f).path h = c.path (h ∘ f) := by
  induction c <;> simp_all only [index, path, Function.comp_apply]

end Net

end

/-!
## Grouping lower-level wires into their parent blocks

The physical register is flat. Contraction at a cut uses products
of block operators. These regrouping identities connect the two
bases and account for the routing used by the actual expansion.
-/

section

variable {S : Ports}

def splitGrid (A B S : Ports) :
    grid (side A B) S ≃ side (grid A S) (grid B S) where
  toFun := fun
    | (.inl a, i) => .inl (a, i)
    | (.inr b, i) => .inr (b, i)
  invFun := fun
    | .inl (a, i) => (.inl a, i)
    | .inr (b, i) => (.inr b, i)
  left_inv x := by rcases x with ⟨a | b, i⟩ <;> rfl
  right_inv x := by cases x <;> rfl

def gridMove (S : Ports) (e : D ≃ B) : grid D S ≃ grid B S :=
  e.prodCongr (Equiv.refl S)

def blocks (M : Act Q (grid B S) (grid A S)) : Act (words S Q) B A :=
  M.submatrix (collect B S Q).symm (collect A S Q).symm

def grouping (U : Space Q (grid B S) (grid A S)) : Space (words S Q) B A :=
  layout (collect B S Q).symm (collect A S Q).symm U

theorem blocks_mem {U : Space Q (grid B S) (grid A S)} {M : Act Q (grid B S) (grid A S)}
    (hm : M ∈ U) : blocks M ∈ grouping U := layout_mem _ _ hm

theorem blocks_mul (M : Act Q (grid C S) (grid B S)) (N : Act Q (grid B S) (grid A S)) :
    blocks (M * N) = blocks M * blocks N :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem blocks_route (e : D ≃ B) (d : C ≃ A) (M : Act Q (grid B S) (grid A S)) :
    blocks (rename (gridMove S e) (gridMove S d) M) = rename e d (blocks M) := rfl

variable {U : Space Q (grid B S) (grid A S)}

theorem grouping_serial (V : Space Q (grid C S) (grid B S)) :
    grouping (serial V U) ≤ serial (grouping V) (grouping U) := by
  rintro _ ⟨M, hm, rfl⟩
  let T := serial (grouping V) (grouping U)
  refine Submodule.span_induction (p := fun m _ => blocks m ∈ T) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [blocks_mul]
    exact serial_mem (blocks_mem ha) (blocks_mem hb)
  · exact T.zero_mem
  · intro a b _ _ ha hb
    exact T.add_mem ha hb
  · intro c a _ ha
    exact T.smul_mem c ha

theorem grouping_parallel (V : Space Q (grid D S) (grid C S)) :
    grouping (route (splitGrid B D S) (splitGrid A C S) (parallel U V)) ≤
      parallel (grouping U) (grouping V) := by
  rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
  let T := parallel (grouping U) (grouping V)
  let lift := fun m => blocks (rename (splitGrid B D S) (splitGrid A C S)
    (Q := Q) (X := Q) m)
  refine Submodule.span_induction (p := fun m _ => lift m ∈ T) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact parallel_mem (blocks_mem ha) (blocks_mem hb)
  · exact T.zero_mem
  · intro a b _ _ ha hb
    exact T.add_mem ha hb
  · intro c a _ ha
    exact T.smul_mem c ha

theorem grouping_route (e : D ≃ B) (d : C ≃ A) :
    grouping (route (gridMove S e) (gridMove S d) U) ≤ route e d (grouping U) := by
  rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
  exact route_mem e d (blocks_mem hm)

def Fits.restrict {b : Boundary Q X} {P : Space Q B A} {R T : Space X B A}
    (u : Fits b P T) (h : R ≤ T) : Fits b P R where
  input := u.input
  output := u.output
  before := u.before
  after := u.after
  inside := h.trans u.inside

end

/-!
## Substitution of a physical recipe at every vertex

The only obligation on a recipe is a one-rectangle calculation.
This file derives the path inclusion for a network of arbitrary
size, including every overlap along its internal wires. Bad children
act on precisely the original marked ports.
-/

section

variable {S : Ports} {G : Alphabet Q} {m k : ℕ} {J : Type}

/-- A finite slot alphabet bounds the number of child occurrences.
An unused slot does not insert an operation. In particular each
rectangle is itself a circuit over exactly the same gate alphabet. -/
structure Book (G : Alphabet Q) (S : Ports) (m : ℕ) where
  recipe : ∀ g, Net G (Fin m) (grid (G.input g) S) (grid (G.output g) S)

namespace Book

variable (P : Book G S m)

/-- Explicit, strictly local obligation, on every matrix on the
marked ports. It contains no depth, computation, or probabilities. -/
def LocalRule (b : Boundary Q (words S Q)) (k : ℕ) : Prop :=
  ∀ g (h : Fin m → Bool), tally h ≤ k →
    grouping ((P.recipe g).path h) ≤
      b.through (Clean (G.input g)) (Clean (G.output g)) (alphabetSpace G g)

def grow : {A B : Ports} → Net G J A B → Net G (J × Fin m) (grid A S) (grid B S)
  | _, _, .gate j g => (P.recipe g).index (Prod.mk j)
  | _, _, .thenDo u v => .thenDo (grow u) (grow v)
  | _, _, .both u v => .wires (.both (grow u) (grow v)) (splitGrid _ _ S) (splitGrid _ _ S)
  | _, _, .wires u i o => .wires (grow u) (gridMove S i) (gridMove S o)

def promote (k : ℕ) (h : J × Fin m → Bool) (j : J) : Bool :=
  decide (k < tally (h ∘ Prod.mk j))

variable {P} {b : Boundary Q (words S Q)}

def LocalRule.fit (r : P.LocalRule b k) (q : Q) (h : J × Fin m → Bool) (c : Net G J A B) :
    Fits b (c.path (promote k h)) (grouping ((P.grow c).path h)) := by
  induction c with
  | gate j g =>
    rw [grow, Net.path_index, Net.path, promote]
    by_cases hj : k < tally (h ∘ Prod.mk j)
    · rw [decide_eq_true hj, ite_eq_left rfl]
      exact Fits.bad b q _
    rw [decide_eq_false hj, ite_eq_right (by decide)]
    exact Fits.good (r g _ (le_of_not_gt hj))
  | thenDo u v hu hv =>
    rw [grow, Net.path, Net.path]
    exact (hv.compose hu).restrict (grouping_serial _)
  | both u v hu hv =>
    rw [grow, Net.path, Net.path, Net.path]
    exact (hu.tensor hv).restrict (grouping_parallel _)
  | wires u i o hu =>
    rw [grow, Net.path, Net.path]
    exact (hu.reroute o i).restrict (grouping_route o i)

/-- Eliminate one physical level on a fixed, arbitrary path. The
logical fault positions are exactly the thresholded child labels.
No independence along time, between wires, or between levels is used. -/
theorem LocalRule.reduce (r : P.LocalRule b k) (q : Q) (h : J × Fin m → Bool)
    (c : Net G J A B) {M : Act Q (grid B S) (grid A S)} (hm : M ∈ (P.grow c).path h)
    {L : B → Mat Q (words S Q)} {R : A → Mat (words S Q) Q}
    (hl : ∀ j, b.read (L j)) (hr : ∀ i, b.write (R i)) :
    bank L * blocks M * bank R ∈ c.path (promote k h) :=
  (r.fit q h c).remove hl hr (blocks_mem hm)

end Book

end

end

end

end FTQCLean.AharonovBenOr.Network
