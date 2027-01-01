/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Code
import FTQCLean.FT.Hamiltonian.UniformDecoder.Deviation.Alg

/-!
# Lemma 15.7: a spacetime stabilizer does not read the first preparations in the basis `X`

The first location of a circuit acting on a qubit `q` may be a preparation of `q` in the basis
`X`. In the ideal run its cell is a fair coin that nothing else sees: the qubit starts in
`|0⟩`, the preparation measures `X` and flips back. A spacetime stabilizer of the circuit
starts from a frame without `X` part (it fixes the initial state), and no location before the
preparation changes the `X` bit of `q`. A preparation in the basis `X` weighs the two values of
its cell with phases that differ by the sign of the `X` bit of the incoming frame on `q`
(`QHam.nu_prepX`), so the frame of the stabilizer has the same phase at both values of the
cell (`QHam.Stab.cph_freshX`). Hence the phase of a spacetime stabilizer at a configuration
does not change when the cells of such preparations are flipped (`QHam.Stab.mono_add_freshX`).

The first preparation is needed: after a measurement in the basis `Z`, a stabilizer may carry
an `X` on the qubit into a second preparation in the basis `X`, and it then weighs the two
values of that cell with opposite signs.

## Main definitions

* `QHam.IsFreshX`: the first location acting on a qubit, a preparation in the basis `X`.

## Main statements

* `QHam.nu_prepX`: the phases of a frame step through a preparation in the basis `X`.
* `QHam.Stab.cph_freshX`: a stabilizer has one phase at the two values of such a cell.
* `QHam.Stab.mono_add_freshX`: the phase of a stabilizer does not see flips of such cells.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Lemma 14.5.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **A chain along two programs in turn** passes through a frame between them. -/
theorem achain_append (D : STower.Circuit Out) (A : Finset D.L) :
    ∀ {P₁ P₂ : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, AChain D A (P₁ ++ P₂) U V →
      ∃ W, AChain D A P₁ U W ∧ AChain D A P₂ W V
  | [], _, U, _, h => ⟨U, rfl, h⟩
  | _ :: P₁, _, _, _, ⟨W', hy, hP⟩ => by
    obtain ⟨W, h1, h2⟩ := achain_append D A (P₁ := P₁) hP
    exact ⟨W, ⟨W', hy, h1⟩, h2⟩

/-- A chain avoiding `A` changes the phases of the cells of its locations only. -/
theorem achain_cph_of_notMem (D : STower.Circuit Out) {A : Finset D.L} :
    ∀ {P : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, AChain D A P U V →
      ∀ l, l ∉ P.map Prod.fst → V.cph l = U.cph l
  | [], U, V, h, _, _ => by
    change U = V at h
    subst h
    rfl
  | x :: P, U, V, ⟨W, ⟨hA, hnA⟩, hP⟩, l, hl => by
    have hl' : l ∉ P.map Prod.fst := fun h => hl (List.mem_cons_of_mem _ h)
    have hx : l ≠ x.1 := fun h => hl (h ▸ List.mem_cons_self)
    rw [achain_cph_of_notMem D hP l hl']
    by_cases hxA : x.1 ∈ A
    · rw [(hA hxA).2.2]
      simp [PFrame.next, Function.update_of_ne hx]
    · obtain ⟨a, ν, π', -, -, -, rfl⟩ := hnA hxA
      simp [PFrame.next, Function.update_of_ne hx]

/-- **The phases of a frame step through a preparation in the basis `X`**: the phases at the
two values of the cell differ by the sign of the `X` bit of the incoming frame on the prepared
qubit (a `Z` before the preparation flips its cell and commutes with the frame up to that
sign). -/
theorem nu_prepX {Q : Type} [Fintype Q] [DecidableEq Q] {h p d : Bool} {q : Q}
    {π π' : Pauli Q} {a : Bool} {ν : Bool → ℂ}
    (hK : ∀ b, skraus true h p d (.prep q) 0 b * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix π' * skraus true h p d (.prep q) 0 (b + a))) (b : Bool) :
    ν b = F2.sign ℂ (π.x q) * ν (b + true) := by
  have e := congrFun (skraus_prep true h p d q)
  simp only [Bool.not_true] at e
  have hW : ∀ b, skraus true h p d (.prep q) 0 b * Pauli.toMatrix (sq true q) =
      (fun _ => (1 : ℂ)) b • (Pauli.toMatrix (1 : Pauli Q) *
        skraus true h p d (.prep q) 0 (b + true)) := fun b => by
    rw [e, e, map_one, Matrix.one_mul, one_smul, pkrS]
    have h1 := pkr_mul_mpow_flip (F := Pauli.toMatrix (sq (!false) q))
      (G := Pauli.toMatrix (sq false q)) (sq_mul_self true q) (sq_anti false q) b true
    simpa [mpow] using h1
  obtain ⟨c₀, hc₀⟩ := exists_skraus_ne_zero true h p d (.prep q)
  have key := push_comm hK hK hW (b := c₀ + a + true)
    (by rwa [(show ∀ x y : Bool, x + y + true + y + true = x by decide) c₀ a])
  simp only [GenPauli.one_x, GenPauli.one_z, dotProduct_zero, zero_dotProduct, sq_x, sq_z,
    ite_true, zero_add, mul_one, one_mul, single_dotProduct, F2.sign_zero] at key
  by_cases hb : b = c₀ + a + true
  · rw [hb]
    exact key
  · have hb' : b + true = c₀ + a + true := by
      revert hb
      exact (show ∀ x y z : Bool, ¬ x = y + z + true → x + true = y + z + true by decide) b c₀ a
    have hb'' : b = c₀ + a + true + true := by
      rw [← hb', (show ∀ x : Bool, x + true + true = x by decide)]
    rw [hb', key, ← mul_assoc, F2.sign_mul_self, one_mul]
    exact congrArg ν hb''

/-- A preparation in the basis `X` with no `X` before it on its qubit has one phase at the two
values of its cell. -/
theorem nu_const_of_prepX {Q : Type} [Fintype Q] [DecidableEq Q] {h p d : Bool} {q : Q}
    {π π' : Pauli Q} {a : Bool} {ν : Bool → ℂ} (hx : π.x q = 0)
    (hK : ∀ b, skraus true h p d (.prep q) 0 b * Pauli.toMatrix π =
      ν b • (Pauli.toMatrix π' * skraus true h p d (.prep q) 0 (b + a))) (c : Bool) :
    ν c = ν false := by
  cases c
  · rfl
  · rw [nu_prepX hK false, hx, F2.sign_zero, one_mul]
    rfl

/-- **The first location acting on a qubit, a preparation in the basis `X`**: `l` prepares a
qubit `q` in the basis `X`, and no location of `E` before it acts on `q`. -/
def IsFreshX (E : STower.Circuit Out) (l : E.L) : Prop :=
  ∃ (q : E.Q) (A B : List (E.L × Op E.Q)), E.prog = A ++ (l, .prep q) :: B ∧
    (∀ y ∈ A, q ∉ y.2.supp) ∧ E.basis l = true

/-- **A spacetime stabilizer has one phase at the two values of the cell of a first
preparation in the basis `X`.** -/
theorem Stab.cph_freshX {E : STower.Circuit Out} {Ω : Finset E.L} {V : PFrame E.L E.Q}
    (hV : Stab E Ω V) {l : E.L} (hl : IsFreshX E l) (c : Bool) : V.cph l c = V.cph l false := by
  obtain ⟨q, A, B, hP, hA, hb⟩ := hl
  obtain ⟨U, hU0, hUu, hch⟩ := hV
  have hx0 : U.pauli.x = 0 := pauli_x_eq_zero_of_act hUu hU0
  have hnd := E.nodup
  rw [hP] at hch hnd
  obtain ⟨W, h1, h2⟩ := achain_append E Ω hch
  rw [List.map_append] at hnd
  have hWx : W.pauli.x q = 0 := by
    have := spath_x_of_notMem q A _ _ W.flip
      (spath_of_achain E (List.Nodup.of_append_left hnd) h1) hA
    rw [hx0] at this
    exact this
  obtain ⟨W₁, ⟨hAs, hnA⟩, hB⟩ := h2
  have hlB : l ∉ B.map Prod.fst := by
    have := (List.nodup_append.mp hnd).2.1
    rw [List.map_cons, List.nodup_cons] at this
    exact this.1
  rw [achain_cph_of_notMem E hB l hlB]
  by_cases hlΩ : l ∈ Ω
  · rw [(hAs hlΩ).2.2]
    simp [PFrame.next]
  · obtain ⟨a, ν, π', -, -, hK, rfl⟩ := hnA hlΩ
    simp only [PFrame.next, Function.update_self]
    have hK' : ∀ b, skraus true (E.had l) (E.ph l) (E.dg l) (.prep q) 0 b *
        Pauli.toMatrix W.pauli = ν b • (Pauli.toMatrix π' *
          skraus true (E.had l) (E.ph l) (E.dg l) (.prep q) 0 (b + a)) := fun b => by
      have := hK b
      simp only [idealK, hb] at this
      exact this
    exact nu_const_of_prepX hWx hK' c

/-- The phase of a frame at a configuration does not change when cells at which its phases
are constant are flipped. -/
theorem mono_add_of_cph {L Q : Type} [Fintype L] [Fintype Q]
    (V : PFrame L Q) (δ : L → Bool) (h : ∀ l, δ l = true → ∀ c, V.cph l c = V.cph l false)
    (t : Cfg L Q) : V.mono (t + (δ, 0)) = V.mono t := by
  simp only [PFrame.mono, Prod.fst_add, Prod.snd_add, add_zero, PFrame.ph]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  cases hδ : δ l
  · simp [hδ]
  · rw [Pi.add_apply, hδ, h l hδ, h l hδ (t.1 l)]

/-- **The phase of a spacetime stabilizer does not see flips of the cells of first preparations
in the basis `X`.** -/
theorem Stab.mono_add_freshX {E : STower.Circuit Out} {Ω : Finset E.L} {V : PFrame E.L E.Q}
    (hV : Stab E Ω V) {δ : E.L → Bool} (hδ : ∀ l, δ l = true → IsFreshX E l)
    (t : Cfg E.L E.Q) : V.mono (t + (δ, 0)) = V.mono t :=
  mono_add_of_cph V δ (fun l hl c => Stab.cph_freshX hV (hδ l hl) c) t

end QHam
