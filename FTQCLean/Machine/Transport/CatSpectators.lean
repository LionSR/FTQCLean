/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatBathCircuit

/-!
# Moving idle faults to the boundary of a cat factory

For a fixed pattern of faulty cells the marked sites can include both
active qubits and idle ones. Expand the system blocks into products
on those two regions. A data factor during preparation commutes to the
start of the contact sequence. Faults on flags and unused
arms during the contacts can commute back to the end of preparation.
This reordering is purely algebraic on system blocks. In particular, it
does not commute or factor any physical bath operations.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat
open PermutationCat.Quantum (evolve evolve_succ)

namespace AtomArray.Transport.Cat.Spectators

noncomputable section

open Cat.Array (window)
open Bath (attach)
open Contacts
open Perturbations (Cut area)

variable {Q U : Type} [Fintype Q] [Fintype U] [DecidableEq Q] [DecidableEq U]
  {n s : ℕ}

section Registers

/-- Tensor product in the register ordering used by the actual array. -/
def tensor (D : Quantum.Op Q) (G : Quantum.Op U) : Quantum.Op (Q ⊕ U) :=
  Matrix.of fun x y => D (fun i => x (.inl i)) (fun i => y (.inl i)) *
    G (fun i => x (.inr i)) (fun i => y (.inr i))

omit [Fintype U] [DecidableEq U] in
theorem tensor_one (G : Quantum.Op U) :
    tensor (1 : Quantum.Op Q) G = Cat.Array.liftMatrix Q G := by
  ext
  simp [tensor, Cat.Array.liftMatrix, Matrix.one_apply, ite_mul]

omit [DecidableEq U] [DecidableEq Q] in
theorem tensor_id :
    tensor (1 : Quantum.Op Q) (1 : Quantum.Op U) = 1 := by
  classical
  rw [tensor_one, Cat.Array.liftMatrix_one]

theorem tensor_mul (D D' : Quantum.Op Q) (G G' : Quantum.Op U) :
    tensor D G * tensor D' G' = tensor (D * D') (G * G') := by
  ext x y
  rw [Matrix.mul_apply, ← (sumArrowEquivProdArrow Q U F2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [tensor, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  exact mul_mul_mul_comm _ _ _ _

theorem tensor_attach (D : Quantum.Op Q) (G H : Quantum.Op U) :
    tensor D G * attach Q H = attach Q (G * H) * D := by
  ext w d
  rw [Matrix.mul_apply, ← (sumArrowEquivProdArrow Q U F2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [tensor, Bath.attach, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.mul_apply]
  change (∑ x, ∑ y, D _ x * G _ y * if x = d then H y 0 else 0) = _
  simp [mul_ite, Finset.mul_sum, mul_comm, mul_assoc]

theorem tensor_evolve (D : Fin n → Quantum.Op Q) (G : Fin n → Quantum.Op U) :
    (evolve fun t => tensor (D t) (G t)) = tensor (evolve D) (evolve G) := by
  induction n with
  | zero => exact tensor_id.symm
  | succ n ih =>
    rw [evolve_succ, evolve_succ D, evolve_succ G, ih, tensor_mul]

theorem evolve_support (D : Fin n → Quantum.Op Q) {S : Finset Q}
    (hd : ∀ t, (D t).IsSupportedOn S) : (evolve D).IsSupportedOn S := by
  induction n with
  | zero => exact Matrix.isSupportedOn_one S
  | succ n ih =>
    rw [evolve_succ]
    exact (ih (fun t => D t.succ) (fun t => hd t.succ)).mul (hd 0)

omit [DecidableEq Q] [DecidableEq U] in
theorem tensor_factors (B : Q ⊕ U → Matrix F2 F2 ℂ) :
    piKron B = tensor (piKron fun i => B (.inl i)) (piKron fun i => B (.inr i)) := by
  ext x y
  simp [tensor, Fintype.prod_sum_type]

omit [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] in
/-- Arbitrarily correlated errors straddling the data and ancillas
are spanned by terms with separate support on the two registers. -/
theorem tensor_span [Finite Q] [Finite U] {S : Finset Q} {T : Finset U} {M : Quantum.Op (Q ⊕ U)}
    (hm : M.IsSupportedOn (S.disjSum T)) :
    M ∈ Submodule.span ℂ {N | ∃ (D : Quantum.Op Q) (G : Quantum.Op U),
      D.IsSupportedOn S ∧ G.IsSupportedOn T ∧ N = tensor D G} := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite U
  have h : M ∈ Subalgebra.toSubmodule
      (supportedOperators (fun _ : Q ⊕ U => F2) (S.disjSum T)).toSubalgebra := hm
  rw [supportedOperators_eq_span_piKron] at h
  refine Submodule.span_mono ?_ h
  rintro L ⟨B, rfl⟩
  refine ⟨_, _, Matrix.isSupportedOn_piKron_ite S (fun i => B (.inl i)),
    Matrix.isSupportedOn_piKron_ite T (fun i => B (.inr i)), ?_⟩
  dsimp only
  rw [tensor_factors]
  simp only [inl_mem_disjSum, inr_mem_disjSum]

/-- Split off a subset of the ancilla wires. Its factor acts trivially
on the data, which may also be noisy on the other side of the split. -/
theorem tail_span {S : Finset (Q ⊕ U)} {T : Finset U} {M : Quantum.Op (Q ⊕ U)}
    (hd : Disjoint S ((∅ : Finset Q).disjSum T))
    (hm : M.IsSupportedOn (S ∪ (∅ : Finset Q).disjSum T)) :
    M ∈ Submodule.span ℂ {N | ∃ (D : Quantum.Op (Q ⊕ U)) (G : Quantum.Op U),
      D.IsSupportedOn S ∧ G.IsSupportedOn T ∧
      N = D * tensor (1 : Quantum.Op Q) G} := by
  let Z := (∅ : Finset Q).disjSum T
  have h : M ∈ Subalgebra.toSubmodule
      (supportedOperators (fun _ : Q ⊕ U => F2) (S ∪ Z)).toSubalgebra := hm
  rw [supportedOperators_eq_span_piKron] at h
  refine Submodule.span_mono ?_ h
  rintro L ⟨B, rfl⟩
  have he : (piKron fun i => if i ∈ Z then B i else 1) =
      tensor (1 : Quantum.Op Q) (piKron fun i => if i ∈ T then B (.inr i) else 1) := by
    rw [tensor_factors]
    simp [Z]
  refine ⟨_, _, Matrix.isSupportedOn_piKron_ite S B,
    Matrix.isSupportedOn_piKron_ite T (fun i => B (.inr i)), ?_⟩
  · rw [← he, piKron_mul]
    refine congrArg piKron (funext fun i => ?_)
    by_cases h : i ∈ S
    · simp [h, show i ∉ Z from disjoint_left.mp hd h]
    · simp [h]

end Registers

section Trajectories

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A time-ordered product of coherent sums lies in any subspace that
contains every term-by-term product. -/
theorem evolve_span (L : Fin n → Matrix I I ℂ) (A : Fin n → Set (Matrix I I ℂ))
    (hl : ∀ t, L t ∈ Submodule.span ℂ (A t)) {S : Submodule ℂ (Matrix I I ℂ)}
    (h : ∀ M, (∀ t, M t ∈ A t) → evolve M ∈ S) : evolve L ∈ S := by
  suffices aux : ∀ C : Matrix I I ℂ,
      (∀ M, (∀ t, M t ∈ A t) → evolve M * C ∈ S) → evolve L * C ∈ S by
    simpa using aux 1 (by simpa using h)
  clear h
  induction n with
  | zero => exact fun C h => h _ (fun t => Fin.elim0 t)
  | succ n ih =>
    intro C h
    rw [evolve_succ, Matrix.mul_assoc]
    refine ih (fun t => L t.succ) (fun t => A t.succ) (fun t => hl t.succ) _ ?_
    intro M hM
    have hx := hl 0
    generalize L 0 = P at hx ⊢
    induction hx using Submodule.span_induction with
    | mem P hP =>
      have hm := h (Fin.cons P M) (by
        intro t
        cases t using Fin.cases with
        | zero => exact hP
        | succ t => exact hM t)
      simpa only [evolve_succ, Fin.cons_zero, Fin.cons_succ, Matrix.mul_assoc] using hm
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Matrix.add_mul, Matrix.mul_add]
      exact S.add_mem hx hy
    | smul c x _ hx =>
      rw [Matrix.smul_mul, Matrix.mul_smul]
      exact S.smul_mem _ hx

omit [DecidableEq I] in
/-- Extend a constraint through multiplication by a fixed operator on
the right. -/
theorem after_span {X : Set (Matrix I I ℂ)} {P : Matrix I I ℂ}
    (hp : P ∈ Submodule.span ℂ X) (B : Matrix I I ℂ)
    {S : Submodule ℂ (Matrix I I ℂ)} (h : ∀ M ∈ X, M * B ∈ S) : P * B ∈ S := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact S.add_mem hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact S.smul_mem _ hx

end Trajectories

section Start

open Cat.Array (bellLayer)

variable (p : Fin (s + 1) → Perm U) (τ : Perm (Fin s))

/-- Actual list of gates for one factory matching with the data present. -/
def stage (Q : Type) [DecidableEq Q] : Cut s → FlatCircuit (Q ⊕ W U s)
  | none => bellLayer Q U s
  | some j => Cat.Array.compare p τ Q j

omit [Fintype Q] in
theorem stages_eq :
    Cat.layers (fun t => stage p τ Q (finSuccEquiv (s + 1) t)) = Cat.Array.prepare p τ Q := by
  rw [layers_succ]
  rfl

theorem stage_ideal (hτ : ∀ j, τ j ≠ j) (c : Cut s) :
    zeroOp (stage p τ Q c) = tensor 1 (zeroOp (Bath.gate p τ c)) := by
  rw [tensor_one]
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  funext w
  obtain ⟨d, u, rfl⟩ : ∃ d u, w = Sum.elim d u :=
    ⟨fun i => w (.inl i), fun i => w (.inr i), by funext i; cases i <;> rfl⟩
  change window (zeroOp (stage p τ Q c) *ᵥ v) d u =
    window (Cat.Array.liftMatrix Q (zeroOp (Bath.gate p τ c)) *ᵥ v) d u
  rw [Cat.Array.window_liftMatrix]
  cases c with
  | none =>
    rw [stage, bellLayer, zeroOp_append, ← mulVec_mulVec,
      Cat.Array.window_controlled bell_matching, Cat.Array.window_hadamards xSites_nodup,
      Bath.gate, start, zeroOp_append, ← mulVec_mulVec]
  | some j =>
    rw [stage, Cat.Array.compare, Cat.Array.window_controlled (Cat.Array.disjoint p τ hτ j),
      Bath.gate, Cat.Array.pulse_eq]

theorem evolve_last {I : Type} [Monoid I] (L : Fin (n + 1) → I) :
    evolve L = L (Fin.last n) * evolve fun i : Fin n => L i.castSucc := by
  rw [evolve, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.prod_cons]
  rfl

theorem insert_last {Z : Fin (n + 1) → Finset Q} {M : Quantum.Op Q}
    (L H : Fin (n + 1) → Quantum.Op Q)
    (hh : ∀ t, (H t).IsSupportedOn (Z t)) (hm : M.IsSupportedOn (Z (Fin.last n))) :
    ∃ G : Fin (n + 1) → Quantum.Op Q, (∀ t, (G t).IsSupportedOn (Z t)) ∧
      M * (evolve fun t => H t * L t) = evolve fun t => G t * L t := by
  refine ⟨Fin.snoc (α := fun _ => Quantum.Op Q) (fun t => H t.castSucc)
    (M * H (Fin.last n)), ?_, ?_⟩
  · intro t
    cases t using Fin.lastCases with
    | cast i => rw [Fin.snoc_castSucc]; exact hh _
    | last => rw [Fin.snoc_last]; exact hm.mul (hh _)
  · rw [evolve_last, evolve_last]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Matrix.mul_assoc]

/-- Each moment contributes an error at the end of its ideal gate
list, supported on a specified region. -/
def errorsAt (Z : Finset U) (m : FlatCircuit U) : Set (Quantum.Op U) :=
  {L | ∃ H : Quantum.Op U, H.IsSupportedOn Z ∧ L = H * zeroOp m}

def acts (G : Finset (Loc U (s + 1))) (c : Cut s) (S : Finset Q) :
    Set (Quantum.Op (Q ⊕ W U s)) :=
  errorsAt (S.disjSum (area p c G)) (stage p τ Q c)

/-- The coherent span of preparations with data noise moved to the
start of the contact sequence. -/
def prepares (G : Finset (Loc U (s + 1))) (S : Finset Q) :
    Submodule ℂ (Quantum.Op (Q ⊕ W U s)) :=
  Submodule.span ℂ {N | ∃ (D : Quantum.Op Q) (H : Cut s → Quantum.Op (W U s)),
    D.IsSupportedOn S ∧ (∀ c, (H c).IsSupportedOn (area p c G)) ∧
      N = tensor D (evolve fun t => H (finSuccEquiv (s + 1) t) *
        zeroOp (Bath.gate p τ (finSuccEquiv (s + 1) t)))}

theorem prep_support (hτ : ∀ j, τ j ≠ j) (G : Finset (Loc U (s + 1))) (S : Finset Q)
    (L : Fin (s + 2) → Quantum.Op (Q ⊕ W U s))
    (hl : ∀ t, L t ∈ acts p τ G (finSuccEquiv (s + 1) t) S) :
    evolve L ∈ prepares p τ G S := by
  let e := finSuccEquiv (s + 1)
  refine evolve_span L (fun t => {N | ∃ (D : Quantum.Op Q) (H : Quantum.Op (W U s)),
    D.IsSupportedOn S ∧ H.IsSupportedOn (area p (e t) G) ∧
      N = tensor D (H * zeroOp (Bath.gate p τ (e t)))}) ?_ ?_
  · intro t
    obtain ⟨M, hm, he⟩ := hl t
    rw [he, stage_ideal p τ hτ]
    refine after_span (tensor_span hm) _ fun N hN => ?_
    obtain ⟨D, H, hd, hh, rfl⟩ := hN
    rw [tensor_mul, Matrix.mul_one]
    exact Submodule.subset_span ⟨D,H,hd,hh,rfl⟩
  · intro M hM
    choose D H hd hh he using hM
    rw [funext he, tensor_evolve]
    refine Submodule.subset_span ⟨evolve D, H ∘ e.symm, evolve_support D hd, ?_, ?_⟩
    · intro c
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hh (e.symm c)
    · simp only [e, Function.comp_apply, Equiv.symm_apply_apply]

/-- When the unused cat wires are brought back across the contacts,
absorb their errors in the last factory cut. -/
theorem last_fault {G : Finset (Loc U (s + 1))}
    (H : Cut s → Quantum.Op (W U s)) (hH : ∀ c, (H c).IsSupportedOn (area p c G))
    {F : Quantum.Op (W U s)} (hf : F.IsSupportedOn (area p (some (Fin.last s)) G)) :
    ∃ R : Faults U s, Supported p G R ∧
      (F * (evolve fun t => H (finSuccEquiv (s + 1) t) *
        zeroOp (Bath.gate p τ (finSuccEquiv (s + 1) t)))) *ᵥ vacuum =
          Amplitude.prepared p τ R := by
  let e := finSuccEquiv (s + 1)
  obtain ⟨L, hl, he⟩ := insert_last (Z := fun t => area p (e t) G)
    (fun t => zeroOp (Bath.gate p τ (e t))) (fun t => H (e t)) (fun t => hH _) hf
  refine ⟨⟨L 0, fun j => L j.succ⟩, ⟨hl 0, fun j => hl j.succ⟩, ?_⟩
  rw [he, evolve_succ, ← mulVec_mulVec, ← mulVec_mulVec]
  exact Bath.cascade_eq (pulse p τ) (fun j => L j.succ) _

end Start

section End

/-- Moving perturbations to the input of a circuit that never couples
the marked region to unmarked wires. -/
theorem pull {S : Finset U} {m : FlatCircuit U} {N : Quantum.Op U}
    (h : Closed S m) (hn : N.IsSupportedOn S) :
    ∃ M : Quantum.Op U, M.IsSupportedOn S ∧ N * zeroOp m = zeroOp m * M := by
  induction m generalizing N with
  | nil => exact ⟨_, hn, by rw [zeroOp_nil, Matrix.mul_one, Matrix.one_mul]⟩
  | cons a m ih =>
    obtain ⟨g, rfl, he⟩ := h a List.mem_cons_self
    obtain ⟨L, hl, hm⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) hn
    rw [zeroOp_gate, ← Matrix.mul_assoc, hm, Matrix.mul_assoc]
    rcases he with hs | hd
    · have hg := g.isSupportedOn_toMatrix.mono hs
      refine ⟨_, (hg.conjTranspose.mul hl).mul hg, ?_⟩
      have hu : g.toMatrix * g.toMatrixᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp g.toMatrix_mem_unitaryGroup
      rw [Matrix.mul_assoc (zeroOp m) g.toMatrix, ← Matrix.mul_assoc g.toMatrix,
        ← Matrix.mul_assoc g.toMatrix, hu, Matrix.one_mul]
    · refine ⟨L, hl, ?_⟩
      rw [Matrix.mul_assoc (zeroOp m) g.toMatrix,
        g.isSupportedOn_toMatrix.commute_of_disjoint hl hd]

omit [Fintype Q] [DecidableEq Q] [DecidableEq U] in
theorem data_support {D : Quantum.Op Q} {S : Finset Q} (hd : D.IsSupportedOn S) :
    (tensor D (1 : Quantum.Op U)).IsSupportedOn (S.disjSum ∅) := by
  constructor
  · rintro x y ⟨u | u, hu, he⟩
    · have h : D (fun i => x (.inl i)) (fun i => y (.inl i)) = 0 :=
        hd.apply_eq_zero (v := u) (by simpa using hu) he
      simp [tensor, h]
    · have h : (fun i => x (.inr i)) ≠ fun i => y (.inr i) :=
        fun hxy => he (congrFun hxy u)
      simp [tensor, Matrix.one_apply, h]
  · intro x y x' y' hx hy he he'
    have h : (fun i => x (.inr i)) = fun i => y (.inr i) :=
      funext fun i => he (.inr i) (by simp)
    have h' : (fun i => x' (.inr i)) = fun i => y' (.inr i) :=
      funext fun i => he' (.inr i) (by simp)
    simp only [tensor, Matrix.of_apply, Matrix.one_apply, h, h', ite_true, mul_one]
    exact hd.2 _ _ _ _ (fun i hi => hx (.inl i) (by simpa using hi))
      (fun i hi => hy (.inl i) (by simpa using hi)) (fun i hi => he (.inl i) (by simpa using hi))
      (fun i hi => he' (.inl i) (by simpa using hi))

/-- Action of both halves on an inserted register of zeroes. -/
theorem meet (A P : Quantum.Op (Q ⊕ U)) (D : Quantum.Op Q) (F G : Quantum.Op U) :
    A * (P * tensor 1 F) * tensor D G * attach Q 1 =
      A * (P * tensor D 1) * attach Q (F * G) := by
  rw [Matrix.mul_assoc A, Matrix.mul_assoc P, tensor_mul, Matrix.one_mul]
  have ht : tensor D (F * G) = tensor D 1 * tensor 1 (F * G) := by
    rw [tensor_mul, Matrix.mul_one, Matrix.one_mul]
  rw [ht, ← Matrix.mul_assoc P, ← Matrix.mul_assoc A, Matrix.mul_assoc,
    tensor_attach, Matrix.mul_one, Matrix.mul_one]

theorem sandwich {I X : Type} [Fintype I] {B : Matrix X I ℂ} {C : Matrix I X ℂ}
    {M : Matrix I I ℂ} {W : Set (Matrix I I ℂ)} {S : Submodule ℂ (Matrix X X ℂ)}
    (hm : M ∈ Submodule.span ℂ W) (h : ∀ P ∈ W, B * P * C ∈ S) : B * M * C ∈ S := by
  induction hm using Submodule.span_induction with
  | mem P hP => exact h P hP
  | zero => simp
  | add P P' _ _ hp hp' =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact S.add_mem hp hp'
  | smul k P _ hp =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact S.smul_mem _ hp

end End

section Resolve

open PermutationCat.Syndrome

variable {J K V : Type} [Fintype J] [Fintype K] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq V] {nx nz : ℕ}
  {A : Matrix J Q F2} {B : Matrix K Q F2}
  (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s)) (a : Ports A V) (b : Ports B V)
  (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz))
  {c : Quantum.Round J K Q V (s + 1)}
  {P M : Quantum.Op (Register J K Q V s)}

-- The wire type contains the data, both banks and all reference flags.
set_option synthInstance.maxSize 1024 in
/-- **Refinement in the presence of idle faults at both stages.**
The data faults from preparation and the errors on idle check wires
during contacts need no extra charges beyond their marked locations. -/
theorem allows (hτ : ∀ j, τ j ≠ j)
    {S : Finset Q} {T : Finset (W (Tips J K V) s)}
    (hs : S.disjSum ∅ ⊆ region a b c.ok (Record (Tips J K V) s))
    (ht : T ⊆ area (Batch.parallel (J ⊕ K) p) (some (Fin.last s))
      (Batch.faults (Sum.elim c.x.faults c.z.faults)))
    (hd : Disjoint (region a b c.ok (Record (Tips J K V) s)) ((∅ : Finset Q).disjSum T))
    (hc : Closed (region a b c.ok _ ∪ (∅ : Finset Q).disjSum T) (Contacts.circuit a b cx cz _))
    (hp : P ∈ prepares (Batch.parallel (J ⊕ K) p) τ
      (Batch.faults (Sum.elim c.x.faults c.z.faults)) S)
    (hm : M ∈ Submodule.span ℂ (errorsAt (region a b c.ok _ ∪ (∅ : Finset Q).disjSum T)
      (Contacts.circuit a b cx cz _)))
    {y : Tips J K V → F2} {z : Record (Tips J K V) s → F2}
    (hr : Batch.Reports c A B z y) :
    c.allows p a b (Bath.acquire Q y z * (M * P * attach Q 1)) := by
  unfold Quantum.Round.allows
  rw [Matrix.mul_assoc M, ← Matrix.mul_assoc]
  refine sandwich hm fun N hN => ?_
  obtain ⟨N, hn, rfl⟩ := hN
  obtain ⟨L, hl, he⟩ := pull hc hn
  rw [he, ← Matrix.mul_assoc (Bath.acquire Q y z) _ L]
  refine sandwich (tail_span hd hl) fun R hR => ?_
  obtain ⟨R, F, hR, hf, rfl⟩ := hR
  rw [← Matrix.mul_assoc _ P]
  unfold prepares at hp
  refine sandwich hp fun X hX => ?_
  obtain ⟨D, H, hD, hH, rfl⟩ := hX
  obtain ⟨Y, hY, hy⟩ := last_fault _ τ H hH (hf.mono ht)
  rw [Matrix.mul_assoc (Bath.acquire Q y z), Matrix.mul_assoc (Bath.acquire Q y z),
    Matrix.mul_assoc (Bath.acquire Q y z), meet, Bath.contract_eq, hy]
  exact Contacts.allows p τ a b cx cz hτ hY hr (Bath.first_fault
    (closed_circuit a b cx cz c.ok).ideal (hR.mul ((data_support hD).mono hs)))

end Resolve

end

end AtomArray.Transport.Cat.Spectators
