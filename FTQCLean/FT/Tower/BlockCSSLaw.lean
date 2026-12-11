/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BlockCSSProgram
import FTQCLean.FT.HGPSingleShotTeleportIdeal
import FTQCLean.FT.HGPSingleShotTeleportLaw
import FTQCLean.FT.Schema.LogicalCSSLaw

/-!
# The noiseless block circuit of a chain of teleported gates

The noiseless circuit that runs a chain of teleported logical gates on `B` blocks of `Q` qubits
(Gottesman `arXiv:1310.2984v3`, Sections 4–6, eqs. (28)–(29)), written in the two-bit model of
`CSSTower.Circuit`. The circuit first prepares every block `i` in the CSS state `|V i⟩` by its
encoding network. Step `k` then prepares the ancilla pair of the gate on the two ancilla blocks
by the encoding network of its CSS state `|A k⟩`, applies the transversal `CNOT` from the data
block to the first ancilla block, measures the data block in the `X` basis and the first ancilla
block in the `Z` basis. Finally every qubit is measured in the `Z` basis.

## Main results

* `SingleShotBlocks.BlockCSS.Prep.circ`, `Prep.bornLaw_circ`: the circuit, whose Born law on
  `|0…0⟩` is the law of its outcome under the uniform tape `Prep.unifTape`.
* `Prep.blockPt_xSt`: every ready block of the noiseless run holds its point in the ideal run
  `TeleChain.idealRun` of the initial points `Prep.initPt` and the outputs `Prep.u₂`.
* `Prep.bellRec_record`, `Prep.finRec_record`: the Bell records are the ideal records
  `TeleChain.idealRec`, and the final records the `X` parts of the ideal final points.
* `Prep.pushforward_initPt`: the read-outs of the initial points are uniform on the product of
  the read-outs of the CSS states.
* `Prep.hgpSympCheck_initPt`, `Prep.frame_u₁_add_u₂_mem`: for `hgp H H`, the initial points have
  zero syndrome and the ancilla pairs satisfy the pair relation of their gates.
* `Prep.bornLaw_corrOut`: the Born law of the corrected read-out is the ideal law.

The record theorems hold for the blocks that are ready (`TeleChain.readyRun`), the blocks
whose point the ideal run keeps: a consumed block holds random bits in the circuit where the
ideal run writes `0`. The final measurement is in the `Z` basis, so `Prep.bornLaw_corrOut`
assumes a read-out that sees only `X` parts.

**Scope restriction (chains without links):** the circuit has no gate for the transversal
`CNOT` that a link of the chain (`TeleChain.link`) applies between two blocks (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 439–443), so the record theorems assume a chain without
links (`∀ k, C.link k = none`). Documented in `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix CSSTower CSSTower.BlockProg FTQCLean.Tower

namespace SingleShotBlocks

namespace TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt)

/-- **The ready blocks of a chain**: `1` on the blocks that hold a live point after `n` steps
(initially every block; after step `k` its output block, while its data and first ancilla
blocks are consumed), `0` on the consumed blocks. -/
def readyRun : ℕ → Fin B → F2 :=
  C.blockRun (fun _ F => F) (fun _ => 1) fun _ _ => 1

/-- **A live block is ready**: the blocks on which the alive indicator
`blockRun 1 (fun j x => x (gate j).data)` is `1` (a step's output is alive when its data block
was) are ready. -/
theorem readyRun_eq_one_of_live (hl : ∀ k, C.link k = none)
    (lk : Fin B × Fin B → (Fin B → F2) → Fin B → F2) {n : ℕ} {i : Fin B}
    (h : C.blockRun lk (fun _ => (1 : F2)) (fun j x => x (C.gate j).data) n i = 1) :
    C.readyRun n i = 1 := by
  rw [C.blockRun_congr_lk hl lk (fun _ F => F)] at h
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [readyRun]
    by_cases hk : n < Nt
    · rw [C.blockRun_succ_of_none _ _ _ hk (hl _)] at h ⊢
      split_ifs at h ⊢ with h₂ h₀
      · rfl
      · exact absurd h zero_ne_one
      · exact ih h
    · simp only [blockRun, hk, ↓reduceDIte] at h ⊢
      exact ih h


end TeleChain

namespace BlockCSS

/-! ### The phase-space points of a CSS state -/

section Phase

variable {Q : Type} [Fintype Q]

/-- **The phase-space points of the CSS state** with `X` stabilizers `V` and `Z` stabilizers
`V^⊥`: the symplectic vectors with `X` part in `V` and `Z` part in `V^⊥`. -/
def cssPhase (V : LinearCode F2 Q) : Submodule F2 (Symp Q F2) :=
  V.comap Symp.x ⊓ V.dual.comap Symp.z

theorem mem_cssPhase {V : LinearCode F2 Q} {v : Symp Q F2} :
    v ∈ cssPhase V ↔ Symp.x v ∈ V ∧ Symp.z v ∈ V.dual :=
  Iff.rfl

variable [DecidableEq Q] {V : LinearCode F2 Q} (D : PivotBasis V)

theorem encX_add (x y : Q → F2) : D.encX (x + y) = D.encX x + D.encX y := by
  funext j
  have h : ∀ p, (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x p + y p else 0) =
      (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x p else 0) +
        (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then y p else 0) := fun p => by
    split_ifs <;> simp
  simp only [PivotBasis.encX, Pi.add_apply, h, sum_add_distrib]
  ring

theorem encX_smul (c : F2) (x : Q → F2) : D.encX (c • x) = c • D.encX x := by
  funext j
  simp only [PivotBasis.encX, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_ite, mul_zero]

theorem encZ_add (x y : Q → F2) : D.encZ (x + y) = D.encZ x + D.encZ y := by
  funext p
  have h : ∀ j, (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x j + y j else 0) =
      (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x j else 0) +
        (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then y j else 0) := fun j => by
    split_ifs <;> simp
  simp only [PivotBasis.encZ, Pi.add_apply, h, sum_add_distrib]
  ring

theorem encZ_smul (c : F2) (x : Q → F2) : D.encZ (c • x) = c • D.encZ x := by
  funext p
  simp only [PivotBasis.encZ, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_ite, mul_zero]

theorem pivIn_add (x y : Q → F2) : D.pivIn (x + y) = D.pivIn x + D.pivIn y := by
  funext q
  simp only [PivotBasis.pivIn, Pi.add_apply]
  split_ifs <;> simp

theorem pivIn_smul (c : F2) (x : Q → F2) : D.pivIn (c • x) = c • D.pivIn x := by
  funext q
  simp only [PivotBasis.pivIn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem offIn_add (x y : Q → F2) : D.offIn (x + y) = D.offIn x + D.offIn y := by
  funext q
  simp only [PivotBasis.offIn, Pi.add_apply]
  split_ifs <;> simp

theorem offIn_smul (c : F2) (x : Q → F2) : D.offIn (c • x) = c • D.offIn x := by
  funext q
  simp only [PivotBasis.offIn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The phase-space point prepared by the encoding network of `D`** from the bits `t` of its
preparations: `X` part `D.encX` of the pivot bits, `Z` part `D.encZ` of the other bits
(`toF_run_encProg_x`, `toF_run_encProg_z`). It is linear in `t`. -/
def encPoint : (Q → F2) →ₗ[F2] Symp Q F2 where
  toFun t := Symp.mk (D.encX (D.pivIn t)) (D.encZ (D.offIn t))
  map_add' t t' := by
    rw [pivIn_add, offIn_add, encX_add, encZ_add, Symp.mk_add]
  map_smul' c t := by
    rw [pivIn_smul, offIn_smul, encX_smul, encZ_smul, RingHom.id_apply, Symp.smul_mk]

theorem encPoint_apply (t : Q → F2) :
    encPoint D t = Symp.mk (D.encX (D.pivIn t)) (D.encZ (D.offIn t)) :=
  rfl

/-- The encoding network prepares a point of the CSS state. -/
theorem encPoint_mem (t : Q → F2) : encPoint D t ∈ cssPhase V :=
  ⟨D.encX_pivIn_mem t, D.encZ_offIn_mem t⟩

/-- **Every point of the CSS state is prepared** by the encoding network, from the `X` bits on
the pivots and the `Z` bits elsewhere. -/
theorem encPoint_eq_of_mem {p : Symp Q F2} (hp : p ∈ cssPhase V) :
    encPoint D (fun q => if q ∈ D.piv then Symp.x p q else Symp.z p q) = p := by
  have h1 : D.pivIn (fun q => if q ∈ D.piv then Symp.x p q else Symp.z p q) =
      D.pivIn (Symp.x p) := by
    funext q
    simp only [PivotBasis.pivIn]
    split_ifs <;> rfl
  have h2 : D.offIn (fun q => if q ∈ D.piv then Symp.x p q else Symp.z p q) =
      D.offIn (Symp.z p) := by
    funext q
    simp only [PivotBasis.offIn]
    split_ifs <;> rfl
  rw [encPoint_apply, h1, h2, D.encX_pivIn_of_mem hp.1, D.encZ_offIn_of_mem_dual hp.2,
    Symp.mk_x_z]

end Phase

/-! ### The data of the block circuit -/

/-- **The noiseless preparations of a chain of teleported gates on `B` blocks of `Q` qubits**:
the CSS code `V i` of the initial state of block `i` and the CSS code `A k` on two blocks of the
ancilla pair of step `k`, each with a pivot basis, whose encoding network prepares it
(Gottesman `arXiv:1310.2984v3`, Sections 5–6: the encoded initial blocks and the ancillas
`(I ⊗ U)|Φ⟩` of the teleported gates). -/
structure Prep (B Nt : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] where
  /-- The `X` code of the initial state of each block. -/
  V : Fin B → LinearCode F2 Q
  /-- The `X` code of the ancilla pair of each step, on its two blocks. -/
  A : Fin Nt → LinearCode F2 (Q ⊕ Q)
  /-- A pivot basis of each initial code. -/
  D : ∀ i, PivotBasis (V i)
  /-- A pivot basis of each ancilla code. -/
  DA : ∀ k, PivotBasis (A k)

namespace Prep

variable {B Nt : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (P : Prep B Nt Q)

/-- **The locations of the block circuit**: the preparations and `CNOT`s of the encoding
network of each initial block, the preparations and `CNOT`s of the encoding network of each
ancilla pair, the transversal `CNOT`, `X` measurement of the data block and `Z` measurement of
the first ancilla block of each step, and the final `Z` measurement of every qubit. -/
abbrev Lab : Type :=
  (Fin B × Q) ⊕ (Σ i, (P.D i).pairs) ⊕ (Fin Nt × (Q ⊕ Q)) ⊕ (Σ k, (P.DA k).pairs) ⊕
    (Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin B × Q)

/-- The preparation of qubit `q` of the initial block `i`. -/
def lP (i : Fin B) (q : Q) : P.Lab := .inl (i, q)

/-- A `CNOT` of the encoding network of the initial block `i`. -/
def lC (i : Fin B) (pr : (P.D i).pairs) : P.Lab := .inr (.inl ⟨i, pr⟩)

/-- The preparation of qubit `q` of the ancilla pair of step `k`. -/
def lAP (k : Fin Nt) (q : Q ⊕ Q) : P.Lab := .inr (.inr (.inl (k, q)))

/-- A `CNOT` of the encoding network of the ancilla pair of step `k`. -/
def lAC (k : Fin Nt) (pr : (P.DA k).pairs) : P.Lab := .inr (.inr (.inr (.inl ⟨k, pr⟩)))

/-- The transversal `CNOT` of step `k` on qubit `q`. -/
def lT (k : Fin Nt) (q : Q) : P.Lab := .inr (.inr (.inr (.inr (.inl (k, q)))))

/-- The `X` measurement of qubit `q` of the data block of step `k`. -/
def lMD (k : Fin Nt) (q : Q) : P.Lab := .inr (.inr (.inr (.inr (.inr (.inl (k, q))))))

/-- The `Z` measurement of qubit `q` of the first ancilla block of step `k`. -/
def lMA (k : Fin Nt) (q : Q) : P.Lab := .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, q)))))))

/-- The final `Z` measurement of a qubit. -/
def lF (iq : Fin B × Q) : P.Lab := .inr (.inr (.inr (.inr (.inr (.inr (.inr iq))))))

/-- **The bases of the block circuit**: `|+⟩` on the pivots of the encoding networks and `|0⟩`
elsewhere, `CNOT`s from control to target, the `X` measurement of the data blocks and `Z`
measurements otherwise. -/
def basis : P.Lab → Bool
  | .inl (i, q) => decide (q ∈ (P.D i).piv)
  | .inr (.inl _) => false
  | .inr (.inr (.inl (k, q))) => decide (q ∈ (P.DA k).piv)
  | .inr (.inr (.inr (.inl _))) => false
  | .inr (.inr (.inr (.inr (.inl _)))) => false
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => true
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => false
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => false

/-- The part of a location: `0` for the initial blocks, `1` for the steps, `2` for the final
measurements. -/
def part : P.Lab → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => 2
  | _ => 1

/-- The block or step of a location of the initial blocks or the steps. -/
def tag : P.Lab → ℕ
  | .inl (i, _) => i
  | .inr (.inl ⟨i, _⟩) => i
  | .inr (.inr (.inl (k, _))) => k
  | .inr (.inr (.inr (.inl ⟨k, _⟩))) => k
  | .inr (.inr (.inr (.inr (.inl (k, _))))) => k
  | .inr (.inr (.inr (.inr (.inr (.inl (k, _)))))) => k
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, _))))))) => k
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => 0

theorem encBasis_init (i : Fin B) : EncBasis (P.D i) P.basis (P.lP i) (P.lC i) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem encBasis_anc (k : Fin Nt) : EncBasis (P.DA k) P.basis (P.lAP k) (P.lAC k) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {T : ℕ} (C : TeleChain B T Nt)

/-- The two blocks of the ancilla pair of step `k`: the first ancilla block and the output
block. -/
def pairEmb (k : Fin Nt) : Q ⊕ Q ↪ Fin B × Q :=
  ⟨Sum.elim (fun q => ((C.gate k).anc₁, q)) (fun q => ((C.gate k).anc₂, q)), by
    have h := (C.gate k).anc₁_ne_anc₂
    intro a b hab
    cases a <;> cases b <;> simp_all [Ne.symm h]⟩

/-- The encoding network of the initial block `i`. -/
noncomputable def initSeg (i : Fin B) : List (P.Lab × CSSTower.Op (Fin B × Q)) :=
  encProg (P.D i) (blockEmb i) (P.lP i) (P.lC i)

/-- **Step `k` of the block circuit** (Gottesman `arXiv:1310.2984v3`, Section 6, eqs.
(28)–(29)): the encoding network of the ancilla pair on the two ancilla blocks, the transversal
`CNOT` from the data block to the first ancilla block, the transversal `X` measurement of the
data block and the transversal `Z` measurement of the first ancilla block. -/
noncomputable def stepSeg (k : Fin Nt) : List (P.Lab × CSSTower.Op (Fin B × Q)) :=
  encProg (P.DA k) (pairEmb C k) (P.lAP k) (P.lAC k) ++
    transCnotProg (P.lT k) (C.gate k).data_ne_anc₁ ++
    transMeasProg (P.lMD k) (C.gate k).data ++ transMeasProg (P.lMA k) (C.gate k).anc₁

/-- The final `Z` measurement of every qubit. -/
noncomputable def finalSeg : List (P.Lab × CSSTower.Op (Fin B × Q)) :=
  measProg P.lF id (univ : Finset (Fin B × Q)).toList

/-- The encoding networks of the first `n` initial blocks. -/
noncomputable def initPre (n : ℕ) : List (P.Lab × CSSTower.Op (Fin B × Q)) :=
  (List.range n).flatMap fun m => if h : m < B then P.initSeg ⟨m, h⟩ else []

/-- The first `n` steps. -/
noncomputable def stepPre (n : ℕ) : List (P.Lab × CSSTower.Op (Fin B × Q)) :=
  (List.range n).flatMap fun m => if h : m < Nt then P.stepSeg C ⟨m, h⟩ else []

/-- **The program of the block circuit**: the initial blocks, the steps, the final
measurements. -/
noncomputable def prog : List (P.Lab × CSSTower.Op (Fin B × Q)) :=
  P.initPre B ++ P.stepPre C Nt ++ P.finalSeg

theorem initPre_succ (n : ℕ) :
    P.initPre (n + 1) = P.initPre n ++ if h : n < B then P.initSeg ⟨n, h⟩ else [] := by
  simp [initPre, List.range_succ, List.flatMap_append]

theorem stepPre_succ (n : ℕ) :
    P.stepPre C (n + 1) = P.stepPre C n ++ if h : n < Nt then P.stepSeg C ⟨n, h⟩ else [] := by
  simp [stepPre, List.range_succ, List.flatMap_append]

/-! #### Distinct labels -/

theorem nodup_flatMap_range {L : Type} (f : ℕ → List L) (tg : L → ℕ)
    (htag : ∀ m, ∀ l ∈ f m, tg l = m) (hnd : ∀ m, (f m).Nodup) (n : ℕ) :
    ((List.range n).flatMap f).Nodup :=
  List.nodup_flatMap.2 ⟨fun m _ => hnd m, List.nodup_range.pairwise_of_forall_ne
    fun a _ b _ hab => List.disjoint_left.2 fun l ha hb => hab ((htag a l ha).symm.trans
      (htag b l hb))⟩

theorem mem_initSeg {i : Fin B} {l : P.Lab} (h : l ∈ (P.initSeg i).map Prod.fst) :
    P.part l = 0 ∧ P.tag l = i := by
  rw [initSeg, map_fst_encProg, List.mem_append, List.mem_map, List.mem_map] at h
  rcases h with ⟨q, -, rfl⟩ | ⟨pr, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem mem_stepSeg {k : Fin Nt} {l : P.Lab} (h : l ∈ (P.stepSeg C k).map Prod.fst) :
    P.part l = 1 ∧ P.tag l = k := by
  simp only [stepSeg, transCnotProg, transMeasProg, List.map_append, map_fst_encProg,
    map_fst_cnotProg, map_fst_measProg, List.mem_append, List.mem_map] at h
  rcases h with (((⟨q, -, rfl⟩ | ⟨pr, -, rfl⟩) | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩ <;>
    exact ⟨rfl, rfl⟩

theorem mem_finalSeg {l : P.Lab} (h : l ∈ P.finalSeg.map Prod.fst) : P.part l = 2 := by
  rw [finalSeg, map_fst_measProg, List.mem_map] at h
  obtain ⟨q, -, rfl⟩ := h
  rfl

theorem mem_initPre {n : ℕ} {l : P.Lab} (h : l ∈ (P.initPre n).map Prod.fst) : P.part l = 0 := by
  rw [initPre, List.map_flatMap, List.mem_flatMap] at h
  obtain ⟨m, -, hm⟩ := h
  split_ifs at hm with hmB
  · exact (P.mem_initSeg hm).1
  · simp at hm

theorem mem_stepPre {n : ℕ} {l : P.Lab} (h : l ∈ (P.stepPre C n).map Prod.fst) :
    P.part l = 1 ∧ P.tag l < n := by
  rw [stepPre, List.map_flatMap, List.mem_flatMap] at h
  obtain ⟨m, hm', hm⟩ := h
  split_ifs at hm with hmN
  · obtain ⟨h1, h2⟩ := P.mem_stepSeg C hm
    exact ⟨h1, h2 ▸ List.mem_range.1 hm'⟩
  · simp at hm

theorem nodup_initSeg (i : Fin B) : ((P.initSeg i).map Prod.fst).Nodup := by
  rw [initSeg, map_fst_encProg, List.nodup_append]
  refine ⟨(nodup_toList _).map fun a b h => by simpa [lP] using h,
    (nodup_toList _).map fun a b h => by simpa [lC] using h, ?_⟩
  intro a ha b hb
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨pr, -, rfl⟩ := List.mem_map.1 hb
  simp [lP, lC]

theorem nodup_stepSeg (k : Fin Nt) : ((P.stepSeg C k).map Prod.fst).Nodup := by
  simp only [stepSeg, transCnotProg, transMeasProg, List.map_append, map_fst_encProg,
    map_fst_cnotProg, map_fst_measProg]
  have h1 := (nodup_toList (univ : Finset (Q ⊕ Q))).map
    (f := P.lAP k) fun a b h => by simpa [lAP] using h
  have h2 := (nodup_toList (univ : Finset (P.DA k).pairs)).map
    (f := P.lAC k) fun a b h => by simpa [lAC] using h
  have h3 := (nodup_toList (univ : Finset Q)).map (f := P.lT k) fun a b h => by simpa [lT] using h
  have h4 := (nodup_toList (univ : Finset Q)).map (f := P.lMD k) fun a b h => by
    simpa [lMD] using h
  have h5 := (nodup_toList (univ : Finset Q)).map (f := P.lMA k) fun a b h => by
    simpa [lMA] using h
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2
    ⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩, h5, ?_⟩ <;>
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map] at ha hb
    aesop (add norm [lAP, lAC, lT, lMD, lMA])

theorem nodup_finalSeg : (P.finalSeg.map Prod.fst).Nodup := by
  rw [finalSeg, map_fst_measProg]
  exact (nodup_toList _).map fun a b h => by simpa [lF] using h

theorem nodup_prog : ((P.prog C).map Prod.fst).Nodup := by
  have hI : ((P.initPre B).map Prod.fst).Nodup := by
    rw [initPre, List.map_flatMap]
    refine nodup_flatMap_range _ P.tag (fun m l hl => ?_) (fun m => ?_) B
    · split_ifs at hl with hm
      · exact (P.mem_initSeg hl).2
      · simp at hl
    · split_ifs with hm
      · exact P.nodup_initSeg _
      · exact List.nodup_nil
  have hS : ((P.stepPre C Nt).map Prod.fst).Nodup := by
    rw [stepPre, List.map_flatMap]
    refine nodup_flatMap_range _ P.tag (fun m l hl => ?_) (fun m => ?_) Nt
    · split_ifs at hl with hm
      · exact (P.mem_stepSeg C hl).2
      · simp at hl
    · split_ifs with hm
      · exact P.nodup_stepSeg C _
      · exact List.nodup_nil
  rw [prog, List.map_append, List.map_append]
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hI, hS, fun a ha b hb hab => ?_⟩,
    P.nodup_finalSeg, fun a ha b hb hab => ?_⟩
  · subst hab
    have := (P.mem_stepPre C hb).1
    rw [P.mem_initPre ha] at this
    exact absurd this (by decide)
  · subst hab
    have h2 := P.mem_finalSeg hb
    rcases List.mem_append.1 ha with ha | ha
    · rw [P.mem_initPre ha] at h2
      exact absurd h2 (by decide)
    · rw [(P.mem_stepPre C ha).1] at h2
      exact absurd h2 (by decide)

theorem mem_map_fst_initPre {i : Fin B} {l : P.Lab} (hl : l ∈ (P.initSeg i).map Prod.fst) :
    l ∈ (P.initPre B).map Prod.fst := by
  rw [initPre, List.map_flatMap, List.mem_flatMap]
  exact ⟨i, List.mem_range.2 i.2, by simp only [i.isLt, ↓reduceDIte]; exact hl⟩

theorem mem_map_fst_stepPre {k : Fin Nt} {l : P.Lab} (hl : l ∈ (P.stepSeg C k).map Prod.fst) :
    l ∈ (P.stepPre C Nt).map Prod.fst := by
  rw [stepPre, List.map_flatMap, List.mem_flatMap]
  exact ⟨k, List.mem_range.2 k.2, by simp only [k.isLt, ↓reduceDIte]; exact hl⟩

theorem complete_prog (l : P.Lab) : l ∈ (P.prog C).map Prod.fst := by
  rw [prog, List.map_append, List.map_append, List.mem_append, List.mem_append]
  rcases l with ⟨i, q⟩ | ⟨i, pr⟩ | ⟨k, q⟩ | ⟨k, pr⟩ | ⟨k, q⟩ | ⟨k, q⟩ | ⟨k, q⟩ | iq
  · refine Or.inl (Or.inl (P.mem_map_fst_initPre (i := i) ?_))
    rw [initSeg, map_fst_encProg]
    exact List.mem_append_left _ (List.mem_map.2 ⟨q, mem_toList.2 (mem_univ _), rfl⟩)
  · refine Or.inl (Or.inl (P.mem_map_fst_initPre (i := i) ?_))
    rw [initSeg, map_fst_encProg]
    exact List.mem_append_right _ (List.mem_map.2 ⟨pr, mem_toList.2 (mem_univ _), rfl⟩)
  all_goals first
    | exact Or.inl (Or.inr (P.mem_map_fst_stepPre C (k := k) (by
        simp [stepSeg, transCnotProg, transMeasProg, map_fst_encProg, map_fst_cnotProg,
          map_fst_measProg, lAP, lAC, lT, lMD, lMA])))
    | exact Or.inr (by simp [finalSeg, map_fst_measProg, lF])

end Prep

/-! ### The circuit and its Born law -/

theorem prepFirst_univ {R L : Type} (Pr : List (L × CSSTower.Op R)) :
    PrepFirst (Set.univ : Set R) Pr := by
  induction Pr with
  | nil => trivial
  | cons x Pr ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact prepFirst_mono (Set.subset_insert q _) ih
    | cnot a b _ => exact ⟨trivial, trivial, ih⟩
    | meas q => exact ⟨trivial, ih⟩
    | wait q => exact ih

namespace Prep

variable {B Nt T : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (P : Prep B Nt Q)
  (C : TeleChain B T Nt)

/-- The labels of the block circuit have decidable equality (assembled one summand at a time,
the instance search failing on the whole sum at once). -/
instance instDecidableEqLab : DecidableEq P.Lab :=
  letI : DecidableEq ((Fin Nt × Q) ⊕ (Fin B × Q)) := inferInstance
  letI : DecidableEq ((Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin B × Q)) := inferInstance
  letI : DecidableEq ((Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin B × Q)) :=
    inferInstance
  letI : DecidableEq ((Σ k, (P.DA k).pairs) ⊕ (Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕
    (Fin B × Q)) := inferInstance
  letI : DecidableEq ((Fin Nt × (Q ⊕ Q)) ⊕ (Σ k, (P.DA k).pairs) ⊕ (Fin Nt × Q) ⊕
    (Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin B × Q)) := inferInstance
  letI : DecidableEq ((Σ i, (P.D i).pairs) ⊕ (Fin Nt × (Q ⊕ Q)) ⊕ (Σ k, (P.DA k).pairs) ⊕
    (Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin Nt × Q) ⊕ (Fin B × Q)) := inferInstance
  inferInstanceAs (DecidableEq (_ ⊕ _))

theorem prepFirst_initPre (n : ℕ) : PrepFirst (∅ : Set (Fin B × Q)) (P.initPre n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [initPre_succ]
    refine prepFirst_append ih ?_
    split_ifs
    · exact prepFirst_encProg _ _ _ _ _
    · trivial

theorem mem_prepped_initPre (r : Fin B × Q) : r ∈ prepped (P.initPre B) := by
  obtain ⟨l, hl⟩ := mem_prepped_encProg (P.D r.1) (blockEmb r.1) (P.lP r.1) (P.lC r.1) r.2
  refine ⟨l, List.mem_flatMap.2 ⟨r.1, List.mem_range.2 r.1.2, ?_⟩⟩
  simp only [r.1.isLt, ↓reduceDIte]
  exact hl

/-- **The block circuit prepares every qubit before it acts on it.** -/
theorem prepFirst_prog : PrepFirst (∅ : Set (Fin B × Q)) (P.prog C) := by
  have hall : ∀ U : Set (Fin B × Q), prepped (P.initPre B) ⊆ U → Set.univ ⊆ U :=
    fun U hU r _ => hU (P.mem_prepped_initPre r)
  refine prepFirst_append (prepFirst_append (P.prepFirst_initPre B)
    (prepFirst_mono (hall _ Set.subset_union_right) (prepFirst_univ _)))
    (prepFirst_mono (hall _ fun r ⟨l, hl⟩ => Or.inr ⟨l, List.mem_append_left _ hl⟩)
      (prepFirst_univ _))

/-- **The noiseless block circuit of the chain `C`** with the preparations `P` and the classical
read-out `rdo` of its record: the CSS circuit (`CSSTower.Circuit`) on the register `Fin B × Q`
with the program `P.prog C` and the bases `P.basis`. -/
noncomputable def circ {Out : Type} (rdo : (P.Lab → Bool) → Out) : CSSTower.Circuit Out where
  Q := Fin B × Q
  L := P.Lab
  prog := P.prog C
  nodup := P.nodup_prog C
  complete := P.complete_prog C
  basis := P.basis
  readout := rdo

/-- The uniform law of the random tape of the block circuit. -/
noncomputable def unifTape (_ : P.Lab → Bool) : ℝ :=
  1 / 2 ^ Fintype.card P.Lab

/-- **The Born law of the noiseless block circuit is the law of its outcome under the uniform
tape** (`CSSTower.Circuit.bornLaw_eq_lawOf`, the circuit preparing every qubit before use): the
Born-rule outcome distribution on `|0…0⟩` of the quantum circuit is the pushforward of the
uniform tape `ω` under the read-out of the record of the two-bit run. -/
theorem bornLaw_circ {Out : Type} [DecidableEq Out] (rdo : (P.Lab → Bool) → Out) :
    (P.circ C rdo).bornLaw 0 =
      ComposableFT.pushforward (fun ω => rdo ((P.circ C rdo).record 0 ω)) P.unifTape := by
  rw [Circuit.bornLaw_eq_lawOf _ (P.prepFirst_prog C)]
  funext x
  simp only [lawOf, ComposableFT.pushforward, unifTape, sum_const, nsmul_eq_mul, mul_one_div]
  rfl

/-! ### The points of the noiseless run -/

/-- **The point of the initial block `i`** prepared from the tape `ω`. -/
def initPt (ω : P.Lab → Bool) (i : Fin B) : Symp Q F2 :=
  encPoint (P.D i) fun q => bf (ω (P.lP i q))

/-- The point of the ancilla pair of step `k` prepared from the tape `ω`, on its two blocks. -/
def pairPt (ω : P.Lab → Bool) (k : Fin Nt) : Symp (Q ⊕ Q) F2 :=
  encPoint (P.DA k) fun q => bf (ω (P.lAP k q))

/-- **The first half of the ancilla pair of step `k`**: its point on the first ancilla block. -/
def u₁ (ω : P.Lab → Bool) (k : Fin Nt) : Symp Q F2 :=
  Symp.mk (fun q => Symp.x (P.pairPt ω k) (.inl q)) fun q => Symp.z (P.pairPt ω k) (.inl q)

/-- **The second half of the ancilla pair of step `k`**: its point on the output block. -/
def u₂ (ω : P.Lab → Bool) (k : Fin Nt) : Symp Q F2 :=
  Symp.mk (fun q => Symp.x (P.pairPt ω k) (.inr q)) fun q => Symp.z (P.pairPt ω k) (.inr q)

/-- **The Bell record of step `k`** read from a record: the `Z` measurements of the first
ancilla block as the `X` part, the `X` measurements of the data block as the `Z` part. -/
def bellRec (rec : P.Lab → Bool) (k : Fin Nt) : Symp Q F2 :=
  Symp.mk (fun q => bf (rec (P.lMA k q))) fun q => bf (rec (P.lMD k q))

/-- The final `Z` measurements of block `i` read from a record. -/
def finRec (rec : P.Lab → Bool) (i : Fin B) : Q → F2 :=
  fun q => bf (rec (P.lF (i, q)))

end Prep

/-- The point of block `i` in the states `sX` of the `X` picture and `sZ` of the `Z` picture. -/
def blockPt {B : ℕ} {Q L : Type} (sX sZ : PSt (Fin B × Q) L) (i : Fin B) : Symp Q F2 :=
  Symp.mk (fun q => toF sX.v (i, q)) fun q => toF sZ.v (i, q)

namespace Prep

variable {B Nt T : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (P : Prep B Nt Q)
  (C : TeleChain B T Nt) (ω : P.Lab → Bool)

/-- **After the encoding networks of the first `n` blocks**, each of these blocks holds its
initial point, in both pictures. -/
theorem blockPt_initPre (n : ℕ) (i : Fin B) (hi : (i : ℕ) < n) :
    blockPt (run P.basis (P.initPre n) 0 ω 0) (run (fun l => !P.basis l) (P.initPre n) 0 ω 0) i =
      P.initPt ω i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    rw [initPre_succ, run_append, run_append]
    by_cases hn : n < B
    · simp only [hn, ↓reduceDIte]
      by_cases hin : (i : ℕ) = n
      · obtain rfl : i = ⟨n, hn⟩ := Fin.ext hin
        rw [blockPt, initPt, encPoint_apply, Symp.mk_inj]
        exact ⟨funext fun q => toF_run_encProg_x (P.D _) P.basis ω (e := blockEmb _)
          (P.encBasis_init _) _ q, funext fun q => toF_run_encProg_z (P.D _) P.basis ω
          (e := blockEmb _) (P.encBasis_init _) _ q⟩
      · have hne : ∀ q q', blockEmb (⟨n, hn⟩ : Fin B) q ≠ (i, q') := fun (q q' : Q) he =>
          hin (congrArg Fin.val (Prod.mk.inj he).1).symm
        rw [← ih (by omega), blockPt, blockPt, initSeg, Symp.mk_inj]
        exact ⟨funext fun q => by
            rw [toF_apply, toF_apply, run_encProg_v_of_notMem _ _ _ _ _ _ _ fun q' => hne q' q],
          funext fun q => by
            rw [toF_apply, toF_apply, run_encProg_v_of_notMem _ _ _ _ _ _ _ fun q' => hne q' q]⟩
    · simp only [hn, ↓reduceDIte, run_nil]
      exact ih (by omega)

end Prep

/-! ### One step of the noiseless run -/

namespace Prep

variable {B Nt T : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (P : Prep B Nt Q)
  (C : TeleChain B T Nt) (ω : P.Lab → Bool)

/-- A step leaves every block other than its three blocks unchanged. -/
theorem run_stepSeg_v_of_ne (β : P.Lab → Bool) (k : Fin Nt) (s : PSt (Fin B × Q) P.Lab)
    {i : Fin B} (hd : i ≠ (C.gate k).data) (h₁ : i ≠ (C.gate k).anc₁)
    (h₂ : i ≠ (C.gate k).anc₂) (q : Q) :
    (run β (P.stepSeg C k) 0 ω s).v (i, q) = s.v (i, q) := by
  rw [stepSeg, run_append, run_append, run_append, run_transMeasProg_v_of_ne (ha := h₁),
    run_transMeasProg_v_of_ne (ha := hd), run_transCnotProg_v_of_ne (ha := hd) (hc := h₁),
    run_encProg_v_of_notMem]
  intro q' he
  rcases q' with q' | q'
  · exact h₁ (congrArg Prod.fst he).symm
  · exact h₂ (congrArg Prod.fst he).symm

/-- The output block of a step holds what its encoding network prepared there. -/
theorem run_stepSeg_v_anc₂ (β : P.Lab → Bool) (k : Fin Nt) (s : PSt (Fin B × Q) P.Lab)
    (q : Q) : (run β (P.stepSeg C k) 0 ω s).v ((C.gate k).anc₂, q) =
      (run β (encProg (P.DA k) (pairEmb C k) (P.lAP k) (P.lAC k)) 0 ω s).v
        ((C.gate k).anc₂, q) := by
  rw [stepSeg, run_append, run_append, run_append,
    run_transMeasProg_v_of_ne (ha := (C.gate k).anc₁_ne_anc₂.symm),
    run_transMeasProg_v_of_ne (ha := (C.gate k).data_ne_anc₂.symm),
    run_transCnotProg_v_of_ne (ha := (C.gate k).data_ne_anc₂.symm)
      (hc := (C.gate k).anc₁_ne_anc₂.symm)]

/-- **After step `k` the output block holds the second half `u₂ k` of the ancilla pair.** -/
theorem blockPt_stepSeg_anc₂ (k : Fin Nt) (sX sZ : PSt (Fin B × Q) P.Lab) :
    blockPt (run P.basis (P.stepSeg C k) 0 ω sX)
        (run (fun l => !P.basis l) (P.stepSeg C k) 0 ω sZ) (C.gate k).anc₂ = P.u₂ ω k := by
  rw [blockPt, u₂, Symp.mk_inj]
  refine ⟨funext fun q => ?_, funext fun q => ?_⟩
  · rw [toF_apply, run_stepSeg_v_anc₂]
    exact toF_run_encProg_x (P.DA k) P.basis ω (e := pairEmb C k) (P.encBasis_anc k) sX (.inr q)
  · rw [toF_apply, run_stepSeg_v_anc₂]
    exact toF_run_encProg_z (P.DA k) P.basis ω (e := pairEmb C k) (P.encBasis_anc k) sZ (.inr q)

/-- **The `Z` measurement of the first ancilla block at step `k`** records the `X` part of the
data block plus that of `u₁ k` (the transversal `CNOT` adds the data onto the ancilla). -/
theorem bf_stepSeg_r_lMA (k : Fin Nt) (sX : PSt (Fin B × Q) P.Lab) (q : Q) :
    bf ((run P.basis (P.stepSeg C k) 0 ω sX).r (P.lMA k q)) =
      toF sX.v ((C.gate k).data, q) + Symp.x (P.u₁ ω k) q := by
  have hinj : Function.Injective (P.lMA k) := fun a b h => by simpa [lMA] using h
  rw [stepSeg, run_append, run_append, run_append, run_transMeasProg_r (hlab := hinj)
    (hβ := fun _ => rfl), run_transMeasProg_v_of_ne (ha := (C.gate k).data_ne_anc₁.symm)]
  have h := toF_run_transCnotProg_dst P.basis ω (P.lT k) (C.gate k).data_ne_anc₁ false
    (fun _ => rfl) (run P.basis (encProg (P.DA k) (pairEmb C k) (P.lAP k) (P.lAC k)) 0 ω sX) q
  simp only [cnotDst, cnotSrc, Bool.false_eq_true, ↓reduceIte, toF_apply] at h
  have h2 : bf ((run P.basis (encProg (P.DA k) (pairEmb C k) (P.lAP k) (P.lAC k)) 0 ω sX).v
      ((C.gate k).anc₁, q)) = Symp.x (P.u₁ ω k) q :=
    toF_run_encProg_x (P.DA k) P.basis ω (e := pairEmb C k) (P.encBasis_anc k) sX (.inl q)
  rw [h, h2, run_encProg_v_of_notMem, toF_apply, add_comm]
  intro q' he
  rcases q' with q' | q'
  · exact (C.gate k).data_ne_anc₁ (congrArg Prod.fst he).symm
  · exact (C.gate k).data_ne_anc₂ (congrArg Prod.fst he).symm

/-- **The `X` measurement of the data block at step `k`** records the `Z` part of the data
block plus that of `u₁ k` (in the `Z` picture the transversal `CNOT` adds the ancilla onto the
data). -/
theorem bf_stepSeg_r_lMD (k : Fin Nt) (sZ : PSt (Fin B × Q) P.Lab) (q : Q) :
    bf ((run (fun l => !P.basis l) (P.stepSeg C k) 0 ω sZ).r (P.lMD k q)) =
      toF sZ.v ((C.gate k).data, q) + Symp.z (P.u₁ ω k) q := by
  have hinj : Function.Injective (P.lMD k) := fun a b h => by simpa [lMD] using h
  rw [stepSeg, run_append, run_append, run_append, run_transMeasProg_r_of_true
    (hβ := fun _ => rfl), run_transMeasProg_r (hlab := hinj) (hβ := fun _ => rfl)]
  have h := toF_run_transCnotProg_dst (fun l => !P.basis l) ω (P.lT k)
    (C.gate k).data_ne_anc₁ true (fun _ => rfl)
    (run (fun l => !P.basis l) (encProg (P.DA k) (pairEmb C k) (P.lAP k) (P.lAC k)) 0 ω sZ) q
  simp only [cnotDst, cnotSrc, ↓reduceIte, toF_apply] at h
  have h2 : bf ((run (fun l => !P.basis l) (encProg (P.DA k) (pairEmb C k) (P.lAP k)
      (P.lAC k)) 0 ω sZ).v ((C.gate k).anc₁, q)) = Symp.z (P.u₁ ω k) q :=
    toF_run_encProg_z (P.DA k) P.basis ω (e := pairEmb C k) (P.encBasis_anc k) sZ (.inl q)
  rw [h, h2, run_encProg_v_of_notMem, toF_apply]
  intro q' he
  rcases q' with q' | q'
  · exact (C.gate k).data_ne_anc₁ (congrArg Prod.fst he).symm
  · exact (C.gate k).data_ne_anc₂ (congrArg Prod.fst he).symm

/-! ### The noiseless run is the ideal run of the chain -/

/-- The state of the `X` picture after the initial blocks and the first `n` steps. -/
noncomputable def xSt (n : ℕ) : PSt (Fin B × Q) P.Lab :=
  run P.basis (P.stepPre C n) 0 ω (run P.basis (P.initPre B) 0 ω 0)

/-- The state of the `Z` picture after the initial blocks and the first `n` steps. -/
noncomputable def zSt (n : ℕ) : PSt (Fin B × Q) P.Lab :=
  run (fun l => !P.basis l) (P.stepPre C n) 0 ω (run (fun l => !P.basis l) (P.initPre B) 0 ω 0)

theorem xSt_succ {n : ℕ} (hn : n < Nt) :
    P.xSt C ω (n + 1) = run P.basis (P.stepSeg C ⟨n, hn⟩) 0 ω (P.xSt C ω n) := by
  rw [xSt, xSt, stepPre_succ, run_append]
  simp only [hn, ↓reduceDIte]

theorem zSt_succ {n : ℕ} (hn : n < Nt) :
    P.zSt C ω (n + 1) =
      run (fun l => !P.basis l) (P.stepSeg C ⟨n, hn⟩) 0 ω (P.zSt C ω n) := by
  rw [zSt, zSt, stepPre_succ, run_append]
  simp only [hn, ↓reduceDIte]

/-- **Every ready block of the noiseless run holds its point in the ideal run of the chain**
(Gottesman `arXiv:1310.2984v3`, Sections 4–5): after `n` steps, a block that is ready holds the
point `idealRun (initPt ω) (u₂ ω) n` in both pictures. -/
theorem blockPt_xSt (hl : ∀ k, C.link k = none) (n : ℕ) (hn : n ≤ Nt) (i : Fin B)
    (hr : C.readyRun n i = 1) :
    blockPt (P.xSt C ω n) (P.zSt C ω n) i =
      C.idealRun TeleChain.linkSymp (P.initPt ω) (P.u₂ ω) n i := by
  induction n generalizing i with
  | zero =>
    have hx : P.xSt C ω 0 = run P.basis (P.initPre B) 0 ω 0 := by
      simp [xSt, stepPre, run_nil]
    have hz : P.zSt C ω 0 = run (fun l => !P.basis l) (P.initPre B) 0 ω 0 := by
      simp [zSt, stepPre, run_nil]
    rw [hx, hz, P.blockPt_initPre ω B i i.isLt]
    rfl
  | succ n ih =>
    have hk : n < Nt := by omega
    rw [TeleChain.readyRun, C.blockRun_succ_of_none _ _ _ hk (hl _)] at hr
    rw [TeleChain.idealRun, C.blockRun_succ_of_none _ _ _ hk (hl _), P.xSt_succ C ω hk,
      P.zSt_succ C ω hk]
    split_ifs at hr ⊢ with h₂ h₀
    · subst h₂
      exact P.blockPt_stepSeg_anc₂ C ω _ _ _
    · exact absurd hr zero_ne_one
    · rw [not_or] at h₀
      rw [← TeleChain.idealRun, ← ih (by omega) i hr, blockPt, blockPt, Symp.mk_inj]
      exact ⟨funext fun q => by rw [toF_apply, toF_apply, P.run_stepSeg_v_of_ne C ω _ _ _
          h₀.1 h₀.2 h₂], funext fun q => by rw [toF_apply, toF_apply,
          P.run_stepSeg_v_of_ne C ω _ _ _ h₀.1 h₀.2 h₂]⟩

/-- Later steps do not overwrite the record of an earlier step. -/
theorem run_stepPre_r_of_tag (β : P.Lab → Bool) (s : PSt (Fin B × Q) P.Lab) {l : P.Lab}
    {m : ℕ} (hl : P.tag l < m) {n : ℕ} (hn : m ≤ n) :
    (run β (P.stepPre C n) 0 ω s).r l = (run β (P.stepPre C m) 0 ω s).r l := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [stepPre_succ, run_append, run_r_of_notMem, ih]
    intro hmem
    split_ifs at hmem with h
    · have h2 : P.tag l = n := (P.mem_stepSeg C hmem).2
      omega
    · simp at hmem

theorem xRun_circ {Out : Type} (rdo : (P.Lab → Bool) → Out) :
    (P.circ C rdo).xRun 0 ω = run P.basis (P.finalSeg) 0 ω (P.xSt C ω Nt) := by
  unfold CSSTower.Circuit.xRun
  exact (run_append _ _ _ _ _ _).trans (congrArg _ (run_append _ _ _ _ _ _))

theorem zRun_circ {Out : Type} (rdo : (P.Lab → Bool) → Out) :
    (P.circ C rdo).zRun 0 ω = run (fun l => !P.basis l) (P.finalSeg) 0 ω (P.zSt C ω Nt) := by
  unfold CSSTower.Circuit.zRun
  exact (run_append _ _ _ _ _ _).trans (congrArg _ (run_append _ _ _ _ _ _))

/-- The record of a location of step `k` is the record of step `k` on the state before it. -/
theorem record_of_step {Out : Type} (rdo : (P.Lab → Bool) → Out) (k : Fin Nt) {l : P.Lab}
    (hl : l ∈ (P.stepSeg C k).map Prod.fst) :
    (P.circ C rdo).record 0 ω l = if P.basis l then
      (run (fun l => !P.basis l) (P.stepSeg C k) 0 ω (P.zSt C ω k)).r l
      else (run P.basis (P.stepSeg C k) 0 ω (P.xSt C ω k)).r l := by
  have htag : P.tag l < k + 1 := by rw [(P.mem_stepSeg C hl).2]; omega
  have hfin : l ∉ P.finalSeg.map Prod.fst := fun h => by
    have := P.mem_finalSeg h
    rw [(P.mem_stepSeg C hl).1] at this
    omega
  have hX : (P.xSt C ω Nt).r l = (run P.basis (P.stepSeg C k) 0 ω (P.xSt C ω k)).r l := by
    rw [xSt, P.run_stepPre_r_of_tag C ω _ _ htag k.isLt, ← xSt, P.xSt_succ C ω k.isLt]
  have hZ : (P.zSt C ω Nt).r l =
      (run (fun l => !P.basis l) (P.stepSeg C k) 0 ω (P.zSt C ω k)).r l := by
    rw [zSt, P.run_stepPre_r_of_tag C ω _ _ htag k.isLt, ← zSt, P.zSt_succ C ω k.isLt]
  unfold CSSTower.Circuit.record
  rw [P.xRun_circ C ω rdo, P.zRun_circ C ω rdo, run_r_of_notMem (h := hfin),
    run_r_of_notMem (h := hfin), hX, hZ]
  rfl

end Prep

/-! ### The records of the noiseless run -/

namespace Prep

variable {B Nt T : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (P : Prep B Nt Q)
  (C : TeleChain B T Nt) (ω : P.Lab → Bool)

theorem lMA_mem_stepSeg (k : Fin Nt) (q : Q) : P.lMA k q ∈ (P.stepSeg C k).map Prod.fst := by
  simp only [stepSeg, transCnotProg, transMeasProg, List.map_append, map_fst_encProg,
    map_fst_cnotProg, map_fst_measProg, List.mem_append, List.mem_map]
  exact Or.inr ⟨q, mem_toList.2 (mem_univ _), rfl⟩

theorem lMD_mem_stepSeg (k : Fin Nt) (q : Q) : P.lMD k q ∈ (P.stepSeg C k).map Prod.fst := by
  simp only [stepSeg, transCnotProg, transMeasProg, List.map_append, map_fst_encProg,
    map_fst_cnotProg, map_fst_measProg, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨q, mem_toList.2 (mem_univ _), rfl⟩)

/-- **The Bell record of the noiseless block circuit at step `k` is the ideal Bell record**
`idealRec` of the chain (Gottesman `arXiv:1310.2984v3`, Sections 4–5), when the data block of
step `k` is ready. -/
theorem bellRec_record (hl : ∀ k, C.link k = none) {Out : Type} (rdo : (P.Lab → Bool) → Out)
    (k : Fin Nt) (hr : C.readyRun k (C.gate k).data = 1) :
    P.bellRec ((P.circ C rdo).record 0 ω) k =
      C.idealRec TeleChain.linkSymp (P.initPt ω) (P.u₁ ω) (P.u₂ ω) k := by
  rw [TeleChain.idealRec, ← P.blockPt_xSt C ω hl k k.isLt.le _ hr]
  refine Symp.ext_xz (funext fun q => ?_) (funext fun q => ?_)
  · simp only [bellRec, blockPt, Symp.x_mk, map_add, Pi.add_apply]
    rw [P.record_of_step C ω rdo k (P.lMA_mem_stepSeg C k q)]
    exact P.bf_stepSeg_r_lMA C ω k _ q
  · simp only [bellRec, blockPt, Symp.z_mk, map_add, Pi.add_apply]
    rw [P.record_of_step C ω rdo k (P.lMD_mem_stepSeg C k q)]
    exact P.bf_stepSeg_r_lMD C ω k _ q

/-- **The final `Z` measurement of a ready block records the `X` part of its ideal point.** -/
theorem finRec_record (hl : ∀ k, C.link k = none) {Out : Type} (rdo : (P.Lab → Bool) → Out)
    (i : Fin B) (hr : C.readyRun Nt i = 1) :
    P.finRec ((P.circ C rdo).record 0 ω) i =
      Symp.x (C.idealRun TeleChain.linkSymp (P.initPt ω) (P.u₂ ω) Nt i) := by
  rw [← P.blockPt_xSt C ω hl Nt le_rfl i hr]
  funext q
  have hnd : ((univ : Finset (Fin B × Q)).toList.map P.lF).Nodup :=
    (nodup_toList _).map fun a b h => by simpa [lF] using h
  simp only [finRec, blockPt, Symp.x_mk, toF_apply]
  unfold CSSTower.Circuit.record
  rw [P.xRun_circ C ω rdo]
  exact congrArg bf (run_measProg_r_of_false P.basis ω P.lF id (fun _ _ => rfl) hnd _
    (mem_toList.2 (mem_univ (i, q))))

end Prep

/-! ### The law of the initial points -/

namespace Prep

variable {B Nt : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (P : Prep B Nt Q)

/-- **The uniform tape is uniform over `F2`**: its image under `toF` is the uniform law on all
of `P.Lab → F2`. -/
theorem pushforward_toF_unifTape :
    ComposableFT.pushforward (toF (Q := P.Lab)) P.unifTape =
      LogicalCSS.unifOn (⊤ : Submodule F2 (P.Lab → F2)) := by
  have hbf : ∀ a : F2, bf (decide (a = 1)) = a := by decide
  have hsurj : Function.Surjective (toF (Q := P.Lab)) := fun y =>
    ⟨fun l => decide (y l = 1), funext fun l => hbf (y l)⟩
  let e := Equiv.ofBijective _ ⟨toF_injective, hsurj⟩
  funext y
  have hy : toF (e.symm y) = y := e.apply_symm_apply y
  rw [LogicalCSS.unifOn_of_mem Submodule.mem_top, ComposableFT.pushforward, Finset.sum_filter,
    Finset.sum_eq_single (e.symm y)]
  · simp only [hy, ↓reduceIte, unifTape]
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      ZMod.card]
    push_cast
    rfl
  · intro ω _ hω
    have hne : toF ω ≠ y := fun h => hω (e.injective (h.trans hy.symm))
    simp only [hne, ↓reduceIte]
  · exact fun h => absurd (mem_univ _) h

variable {O : Type} [AddCommGroup O] [Module F2 O]

/-- The read-out of the initial points as a linear map of the tape (over `F2`). -/
def initMap (rd : Symp Q F2 →ₗ[F2] O) : (P.Lab → F2) →ₗ[F2] (Fin B → O) :=
  LinearMap.pi fun i => rd ∘ₗ encPoint (P.D i) ∘ₗ LinearMap.funLeft F2 F2 (P.lP i)

/-- **The read-outs of the initial points range over the product of the read-outs of the CSS
states.** -/
theorem map_top_initMap (rd : Symp Q F2 →ₗ[F2] O) :
    (⊤ : Submodule F2 (P.Lab → F2)).map (P.initMap rd) =
      Submodule.pi Set.univ fun i => (cssPhase (P.V i)).map rd := by
  ext y
  rw [Submodule.mem_pi]
  constructor
  · rintro ⟨t, -, rfl⟩ i -
    exact ⟨_, encPoint_mem (P.D i) _, rfl⟩
  · intro hy
    choose p hp hpy using fun i => Submodule.mem_map.1 (hy i (Set.mem_univ i))
    refine ⟨Sum.elim (fun iq => if iq.2 ∈ (P.D iq.1).piv then Symp.x (p iq.1) iq.2
      else Symp.z (p iq.1) iq.2) 0, Submodule.mem_top, funext fun i => ?_⟩
    rw [← hpy i]
    exact congrArg rd (encPoint_eq_of_mem (P.D i) (hp i))

/-- **The law of the read-outs of the initial points** (Gottesman `arXiv:1310.2984v3`,
Section 6, eq. (28): each initial block is prepared in its CSS state): under the uniform tape,
the read-outs `i ↦ rd (initPt ω i)` are uniform on the product of the images under `rd` of the
phase-space points of the CSS states `|V i⟩`. -/
theorem pushforward_initPt [Finite O] [DecidableEq O] (rd : Symp Q F2 →ₗ[F2] O) :
    ComposableFT.pushforward (fun ω i => rd (P.initPt ω i)) P.unifTape =
      LogicalCSS.unifOn (Submodule.pi Set.univ fun i => (cssPhase (P.V i)).map rd) := by
  have h : (fun ω i => rd (P.initPt ω i)) = P.initMap rd ∘ toF := rfl
  rw [h, ComposableFT.pushforward_comp, P.pushforward_toF_unifTape, LogicalCSS.pushforward_unifOn,
    P.map_top_initMap]

end Prep

/-! ### The tape hypotheses for the hypergraph-product chain -/

section HGP

open SingleShotCSS HGPSSF CircuitMemory

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B Nt T : ℕ} (P : Prep B Nt (Qb κ ι))

namespace Prep

/-- **The initial points have zero syndrome** when every initial code lies between the `X`
stabilizers of `hgp H H` and the dual of its `Z` stabilizers (the initial blocks are prepared in
code states of `hgp H H`). -/
theorem hgpSympCheck_initPt
    (hV : ∀ i, (hgpEngineCode H).C_X ≤ P.V i ∧ P.V i ≤ (hgpEngineCode H).C_Z.dual)
    (ω : P.Lab → Bool) (i : Fin B) : hgpSympCheck H *ᵥ P.initPt ω i = 0 := by
  obtain ⟨hx, hz⟩ := mem_cssPhase.1 (encPoint_mem (P.D i) fun q => bf (ω (P.lP i q)))
  have h1 := (hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 ((hV i).2 hx)
  have h2 := (hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 (LinearCode.dual_anti (hV i).1 hz)
  rw [initPt, ← Symp.mk_x_z (encPoint _ _), Symp.mk, sumCheck_mulVec_sumElim, h1, h2,
    Sum.elim_zero_zero]

/-- **The ancilla pairs satisfy the pair relation of their gates** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): when the ancilla pair of step `k` is prepared in
the CSS state `(G k).anc` of the gate, `(G k).frame (u₁ k) + u₂ k` is a stabilizer of
`hgp H H`. -/
theorem frame_u₁_add_u₂_mem (G : Fin Nt → HGPCSSGate H) (hA : ∀ k, P.A k = (G k).anc)
    (ω : P.Lab → Bool) (k : Fin Nt) : (G k).frame (P.u₁ ω k) + P.u₂ ω k ∈ hgpSympStab H := by
  have hm : P.pairPt ω k ∈ cssPhase (P.A k) := encPoint_mem _ _
  rw [hA k] at hm
  obtain ⟨hx, hz⟩ := mem_cssPhase.1 hm
  rw [HGPCSSGate.anc] at hx hz
  rw [LinearCode.dual_dual] at hz
  have hx' := dual_graphStab_le (hgpEngineCode H) (hgpHZ_mulVec_eq_zero_iff_mem_dual H)
    (hgpHX_mulVec_eq_zero_iff_mem_dual H) (G k).isFramePair hx
  rw [mem_graphStab_iff] at hx' hz
  rw [← hgpEngineCode_sympStab, CSSCode.mem_sympStab, HGPCSSGate.frame, cssFrame_apply,
    map_add, map_add, Symp.x_mk, Symp.z_mk, add_comm, add_comm ((G k).Lz _)]
  exact ⟨hx'.2, hz.2⟩

variable {O : Type} [AddCommGroup O] [Module F2 O]

/-- **The corrected read-out of the block circuit**: the read-out `m` reads by `rd` the final
`Z` record of block `m.1.2` plus the Pauli frame computed by `Γ` from the Bell records. -/
def corrOut (C : TeleChain B T Nt) (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (fin : Finset (Fin (T + 1) × Fin B))
    (rec : P.Lab → Bool) (m : fin) : O :=
  rd (Symp.mk (P.finRec rec m.1.2) 0 +
    C.frameRun TeleChain.linkSymp Γ 0 (P.bellRec rec) Nt m.1.2)

/-- **The Born law of the corrected read-out of the noiseless block circuit is the ideal law**
(Gottesman `arXiv:1310.2984v3`, Sections 4–6): with a read-out `rd` that sees only `X` parts
(a `Z`-basis read-out), when the data block of every step and the block of every final read-out
are ready, the Born law of the circuit on `|0…0⟩` is the pushforward of the uniform tape under
the ideal corrected outcomes `idealOut` of the initial points `initPt`, the ideal Bell records
`idealRec` and the ideal final points. -/
theorem bornLaw_corrOut [DecidableEq O] (C : TeleChain B T Nt) (hl : ∀ k, C.link k = none)
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) (fin : Finset (Fin (T + 1) × Fin B))
    (hready : ∀ k : Fin Nt, C.readyRun k (C.gate k).data = 1)
    (hfin : ∀ m ∈ fin, C.readyRun Nt m.2 = 1) :
    (P.circ C (P.corrOut C Γ rd fin)).bornLaw 0 =
      ComposableFT.pushforward (fun ω => fun m : fin => idealOut C Γ rd 0
        (C.idealRec TeleChain.linkSymp (P.initPt ω) (P.u₁ ω) (P.u₂ ω))
        (fun m => C.idealRun TeleChain.linkSymp (P.initPt ω) (P.u₂ ω) Nt m.2) m.1)
        P.unifTape := by
  rw [P.bornLaw_circ]
  congr 1
  funext ω m
  have hb : P.bellRec ((P.circ C (P.corrOut C Γ rd fin)).record 0 ω) =
      C.idealRec TeleChain.linkSymp (P.initPt ω) (P.u₁ ω) (P.u₂ ω) :=
    funext fun k => P.bellRec_record C ω hl _ k (hready k)
  simp only [corrOut, idealOut]
  rw [hb, P.finRec_record C ω hl _ _ (hfin m.1 m.2), map_add, map_add, ← hrdx]

end Prep

end HGP

end BlockCSS

end SingleShotBlocks
