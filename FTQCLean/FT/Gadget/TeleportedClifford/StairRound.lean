/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.ShorRound

/-!
# The teleported measurement of a logical Clifford operator of any finite order

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3) with
Theorems 13.1 and 13.2. The proof of Lemma 13.5 measures an operator `Ū` with `Ū^r = 1` with a
verified cat state of qudits of dimension `r`: the cat value `b` switches on `Ū^b`, and the sum
of the readouts of the qudits after inverse Fourier transforms is the reported value. For a
logical Clifford operator of a stabilizer code, `Ū^b` is realized here by `n ≥ r - 1` teleported
steps in sequence, step `j` being the gadget of `FTQCLean.FT.Gadget.TeleportedClifford.ShorRound`
that selects `Ū` when `j < b` and the identity otherwise. Every location of every step has its own
cat qudit, which controls the selection of its gate. No transversal implementation of `Ū` and no
fault tolerance of switched-off gates is assumed.

## Main statements

* `MuxRound.roundOne_isMeasRound`: a round of a fault-tolerant gadget with selected gates whose
  locations form one group is a round of the measurement of `Ū`.
* `MuxRound.stair_isMeasRound`: a round of a staircase of `n ≥ r - 1` gadgets, each selecting
  between `1` and `Ū` by the value of a qubit (`MuxRound.IsMuxFT` with `r = 2`), controlled by
  qudits of dimension `r`, is a round of the measurement of `Ū`.
* `Magic133Det.StairRound.isMeasRound`: a round of the teleported measurement of a logical
  Clifford operator `Ū` with `Ū^r = 1` of any stabilizer code is a round of the measurement of
  `Ū`, with as many faults as the branch has.
-/

open Finset Matrix QCode
open CliffordMeasurement (zpowMod)

namespace MuxRound

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {D : IdealDecoder C t L} {Ubar : Matrix L L ℂ} {r : ℕ} [NeZero r]

/-! ### Gadgets with one group of locations -/

section One

variable {P V : Type} [Fintype P] [DecidableEq P] [AddCommGroup V] [Module ℂ V]

/-- **The Kraus operator of one round of the cat-state measurement of a gadget `Φ` whose
locations form one group**, for the cat state `γ` and the readout `m`:
`∑_c γ(c) Φ(p ↦ ∑_x ⟨m_p|F†|x⟩ Λ p x (c p))`. -/
noncomputable def roundOne
    (Φ : MultilinearMap (RingHom.id ℂ) (fun _ : P => V) (Matrix (∀ i, X i) (∀ i, X i) ℂ))
    (Λ : P → ZMod r → ZMod r → V) (γ : (P → ZMod r) → ℂ) (m : P → ZMod r) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  ∑ c, γ c • Φ fun p => ∑ x, QuditCat.qAmp (m p) x • Λ p x (c p)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- A round with one group of locations is a round with an empty second group. -/
theorem roundOne_eq_round₂
    (Φ : MultilinearMap (RingHom.id ℂ) (fun _ : P => V) (Matrix (∀ i, X i) (∀ i, X i) ℂ))
    (Λ : P → ZMod r → ZMod r → V) (γ : (P → ZMod r) → ℂ) (m : P → ZMod r) :
    roundOne Φ Λ γ m = round₂ (LinearMap.lsmul ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)).flip Φ
      (MultilinearMap.constOfIsEmpty (RingHom.id ℂ) (fun _ : Empty => ℂ) (1 : ℂ)) Λ
      (fun e => e.elim) (QuditVerifiedCat.reindex (Equiv.sumEmpty P Empty).symm γ)
      (Sum.elim m fun e => e.elim) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.sumEmpty P Empty) (Equiv.refl _)).symm _ _
    fun c => ?_
  simp [QuditVerifiedCat.reindex, Function.comp_def]

/-- **One round of a fault-tolerant gadget with selected gates whose locations form one group**,
with a cat state passing the `s`-filter of the qudit cat code and faults at the locations `T`, is
a round of the measurement of `Ū` with `s₀ + s + #T` faults reporting `∑ m`. The gadget `Φ` is a
fault-tolerant gate gadget for `Ū^a` with `s₀ + #A` faults when the locations of `A` carry
arbitrary operators of the locations and the others the operators selected by `a`, and its
fault-free versions act on the code as `λ Ū^a` when `s₀ = 0`. -/
theorem roundOne_isMeasRound [Nonempty L] (hpow : Ubar ^ r = 1)
    {Φ : MultilinearMap (RingHom.id ℂ) (fun _ : P => V) (Matrix (∀ i, X i) (∀ i, X i) ℂ)}
    {Γ : P → ZMod r → V} {loc : P → Submodule ℂ V} {s₀ : ℕ} (hmem : ∀ p a, Γ p a ∈ loc p)
    (hclean : s₀ = 0 → ∃ lam : ℂ, ∀ a : ZMod r,
      Φ (fun p => Γ p a) * D.enc.toMatrix = lam • (D.enc.toMatrix * zpowMod Ubar a))
    (hfault : ∀ (A : Finset P) (a : ZMod r) (R : P → V), (∀ p ∉ A, R p = Γ p a) →
      (∀ p ∈ A, R p ∈ loc p) → D.IsFTGate (zpowMod Ubar a) (Φ R) (s₀ + A.card))
    (m : P → ZMod r) {s : ℕ} {γ : (P → ZMod r) → ℂ}
    (hγ : γ ∈ filterSpace (X := fun _ : P => ZMod r) (QuditCat.catCode r P) s)
    {T : Finset P} {Λ : P → ZMod r → ZMod r → V} (hΛ : ∀ p ∉ T, IsCleanAt (Γ p) (Λ p))
    (hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ loc p) :
    D.IsMeasRound Ubar (s₀ + s + T.card) (∑ p, m p) (roundOne Φ Λ γ m) := by
  have hI : IsMuxFT (r := r) D Ubar (LinearMap.lsmul ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)).flip Φ
      (MultilinearMap.constOfIsEmpty (RingHom.id ℂ) (fun _ : Empty => ℂ) (1 : ℂ)) Γ
      (fun e => e.elim) loc (fun _ => ⊥) s₀ :=
    { mem_s := hmem
      mem_c := fun e => e.elim
      clean := fun h0 => by
        obtain ⟨lam, hlam⟩ := hclean h0
        exact ⟨lam, fun a => by simpa using hlam a⟩
      faultProp := fun As Ac a Rs Rc hRs hRsA _ _ => by
        rw [Subsingleton.elim Ac ∅, Finset.card_empty, add_zero]
        simpa using hfault As a Rs hRs hRsA }
  have h := hI.round₂_isMeasRound hpow (Sum.elim m fun e => e.elim)
    (QuditVerifiedCat.reindex_mem_filterSpace (Equiv.sumEmpty P Empty).symm hγ)
    (T := T.map Function.Embedding.inl) (Λs := Λ) (Λc := fun e => e.elim)
    (fun p hp => hΛ p fun h => hp (Finset.mem_map_of_mem _ h))
    (fun p hp => hΛT p ((Finset.mem_map' _).1 hp)) (fun e => e.elim) (fun e => e.elim)
  have e1 : (T.map (Function.Embedding.inl (β := Empty))).card = T.card := Finset.card_map _
  have e2 : ∑ p, Sum.elim m (fun e : Empty => e.elim) p = ∑ p, m p := by
    simp [Fintype.sum_sum_type]
  rw [e1, e2] at h
  rw [roundOne_eq_round₂]
  exact h

end One

/-! ### Staircases of gadgets selected by qubits -/

section Stair

variable {n : ℕ}

/-- **A product of fault-tolerant gate gadgets is a fault-tolerant gate gadget of the product**,
with the sum of the faults. -/
theorem isFTGate_list_prod {k : ℕ} {U : Fin k → Matrix L L ℂ}
    {op : Fin k → Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : Fin k → ℕ}
    (h : ∀ j, D.IsFTGate (U j) (op j) (s j)) :
    D.IsFTGate (List.ofFn U).prod (List.ofFn op).prod (∑ j, s j) := by
  induction k with
  | zero => simpa using D.isFTGate_one
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
      Nat.add_comm (s 0)]
    exact (ih fun j => h j.succ).comp D (h 0)

/-- **Gadgets acting on the code as `λ_j U_j` compose to `(∏ λ_j) ∏ U_j`.** -/
theorem list_prod_mul_eq_smul {k : ℕ} {op : Fin k → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {U : Fin k → Matrix L L ℂ} {E : Matrix (∀ i, X i) L ℂ} {lam : Fin k → ℂ}
    (h : ∀ j, op j * E = lam j • (E * U j)) :
    (List.ofFn op).prod * E = (∏ j, lam j) • (E * (List.ofFn U).prod) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      Matrix.mul_assoc, ih fun j => h j.succ, Matrix.mul_smul, ← Matrix.mul_assoc, h 0,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm]

/-- The value of the qubit selecting step `j` of a staircase at the qudit value `a`: `1` when
`j < a`, `0` otherwise. -/
def stairBit (j : Fin n) (a : ZMod r) : ZMod 2 := if j.val < a.val then 1 else 0

/-- **The steps of a staircase select `Ū^a`**: when `r ≤ n + 1`, the product over the steps
`j < n` of `Ū` if `j < a` and `1` otherwise is `Ū^a`. -/
theorem list_prod_zpowMod_stairBit (hn : r ≤ n + 1) (U : Matrix L L ℂ) (a : ZMod r) :
    (List.ofFn fun j : Fin n => zpowMod U (stairBit j a)).prod = zpowMod U a := by
  have hbit : ∀ j : Fin n, zpowMod U (stairBit j a) = if j.val < a.val then U else 1 := by
    intro j
    rw [Magic133Det.zpowMod_two, stairBit]
    split_ifs <;> simp_all
  have hpow : ∀ k m : ℕ,
      (List.ofFn fun j : Fin m => if j.val < k then U else 1).prod = U ^ min m k := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.prod_cons, List.prod_nil, mul_one]
      rw [ih]
      split_ifs with h
      · rw [← pow_succ]
        congr 1
        omega
      · rw [mul_one]
        congr 1
        omega
  simp_rw [hbit]
  rw [hpow, zpowMod]
  have := a.val_lt
  congr 1
  omega

variable {Ls Lc Vs Vc Ws Wc : Type} [Fintype Ls] [DecidableEq Ls] [Fintype Lc]
  [DecidableEq Lc] [AddCommGroup Vs] [Module ℂ Vs] [AddCommGroup Vc] [Module ℂ Vc]
  [AddCommGroup Ws] [Module ℂ Ws] [AddCommGroup Wc] [Module ℂ Wc]

/-- **The staircase of the gadgets** `B_j(Ψs_j(·), Ψc_j(·))`, `j < n`: their ordered product, as a
multilinear function of the operators of all their locations. An operator of a location of `Ls`
is the first component of a pair, one of a location of `Lc` the second. -/
noncomputable def stairML (B : Fin n → Ws →ₗ[ℂ] Wc →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (Ψs : Fin n → MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws)
    (Ψc : Fin n → MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Vc) Wc) :
    MultilinearMap (RingHom.id ℂ) (fun _ : (Σ _ : Fin n, Ls ⊕ Lc) => Vs × Vc)
      (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  (MultilinearMap.mkPiAlgebraFin ℂ n (Matrix (∀ i, X i) (∀ i, X i) ℂ)).compMultilinearMap
    fun j => PauliFrame.ECCircuit.mlSumElim (B j)
      ((Ψs j).compLinearMap fun _ => LinearMap.fst ℂ Vs Vc)
      ((Ψc j).compLinearMap fun _ => LinearMap.snd ℂ Vs Vc)

omit [Fintype Ls] [DecidableEq Ls] [Fintype Lc] [DecidableEq Lc] in
/-- The staircase at the operators `R` is the ordered product of its gadgets, the gadget `j` at
the first components of `R` on its locations of `Ls` and the second ones on those of `Lc`. -/
theorem stairML_apply (B : Fin n → Ws →ₗ[ℂ] Wc →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (Ψs : Fin n → MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws)
    (Ψc : Fin n → MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Vc) Wc)
    (R : (Σ _ : Fin n, Ls ⊕ Lc) → Vs × Vc) :
    stairML B Ψs Ψc R = (List.ofFn fun j => B j (Ψs j fun q => (R ⟨j, Sum.inl q⟩).1)
      (Ψc j fun q => (R ⟨j, Sum.inr q⟩).2)).prod :=
  rfl

/-- The selected operators of the locations of a staircase at the qudit value `a`: those of step
`j` at the qubit value `stairBit j a`, as the first or the second component of a pair. -/
def stairGate (Γs : Fin n → Ls → ZMod 2 → Vs) (Γc : Fin n → Lc → ZMod 2 → Vc)
    (p : Σ _ : Fin n, Ls ⊕ Lc) (a : ZMod r) : Vs × Vc :=
  Sum.elim (fun q => (Γs p.1 q (stairBit p.1 a), 0)) (fun q => (0, Γc p.1 q (stairBit p.1 a)))
    p.2

/-- The operators of the locations of a staircase: those of the location in the first or the
second component, and zero in the other. -/
def stairLoc (locS : Ls → Submodule ℂ Vs) (locC : Lc → Submodule ℂ Vc)
    (p : Σ _ : Fin n, Ls ⊕ Lc) : Submodule ℂ (Vs × Vc) :=
  Sum.elim (fun q => (locS q).prod ⊥) (fun q => (⊥ : Submodule ℂ Vs).prod (locC q)) p.2

/-- **A round of a staircase of gadgets selected by qubits, controlled by qudits** (Lemma 13.5).
Let the gadgets `B_j(Ψs_j(·), Ψc_j(·))`, `j < n`, be fault-tolerant gadgets for `Ū^b` with gates
selected by a qubit `b` (`IsMuxFT` with `r = 2`), with `s₀ j` faults, and let `r ≤ n + 1`,
`Ū^r = 1`. Give every location of every step its own qudit of a cat state of dimension `r`
passing the `s`-filter of the cat code, the qudit value `a` selecting the gate of the qubit value
`stairBit j a`, and faults at the locations `T`. The round is a round of the measurement of `Ū`
with `∑ s₀ j + s + #T` faults reporting `∑ m`. -/
theorem stair_isMeasRound [Nonempty L] (hpow : Ubar ^ r = 1) (hn : r ≤ n + 1)
    {B : Fin n → Ws →ₗ[ℂ] Wc →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ψs : Fin n → MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws}
    {Ψc : Fin n → MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Vc) Wc}
    {Γs : Fin n → Ls → ZMod 2 → Vs} {Γc : Fin n → Lc → ZMod 2 → Vc}
    {locS : Ls → Submodule ℂ Vs} {locC : Lc → Submodule ℂ Vc} {s₀ : Fin n → ℕ}
    (h : ∀ j, IsMuxFT (r := 2) D Ubar (B j) (Ψs j) (Ψc j) (Γs j) (Γc j) locS locC (s₀ j))
    (m : (Σ _ : Fin n, Ls ⊕ Lc) → ZMod r) {s : ℕ}
    {γ : ((Σ _ : Fin n, Ls ⊕ Lc) → ZMod r) → ℂ}
    (hγ : γ ∈ filterSpace (X := fun _ : (Σ _ : Fin n, Ls ⊕ Lc) => ZMod r)
      (QuditCat.catCode r (Σ _ : Fin n, Ls ⊕ Lc)) s)
    {T : Finset (Σ _ : Fin n, Ls ⊕ Lc)}
    {Λ : (Σ _ : Fin n, Ls ⊕ Lc) → ZMod r → ZMod r → Vs × Vc}
    (hΛ : ∀ p ∉ T, IsCleanAt (stairGate Γs Γc p) (Λ p))
    (hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ stairLoc locS locC p) :
    D.IsMeasRound Ubar (∑ j, s₀ j + s + T.card) (∑ p, m p)
      (roundOne (stairML B Ψs Ψc) Λ γ m) := by
  refine roundOne_isMeasRound hpow (Γ := stairGate Γs Γc) (loc := stairLoc locS locC) ?_ ?_ ?_
    m hγ hΛ hΛT
  · rintro ⟨j, q | q⟩ a
    · exact Submodule.mem_prod.2 ⟨(h j).mem_s q _, Submodule.zero_mem _⟩
    · exact Submodule.mem_prod.2 ⟨Submodule.zero_mem _, (h j).mem_c q _⟩
  · intro h0
    have h0' : ∀ j, s₀ j = 0 := fun j => Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_univ j)
    choose lam hlam using fun j => (h j).clean (h0' j)
    refine ⟨∏ j, lam j, fun a => ?_⟩
    rw [stairML_apply, ← list_prod_zpowMod_stairBit hn Ubar a]
    exact list_prod_mul_eq_smul fun j => hlam j (stairBit j a)
  · intro A a R hR hRA
    set Aj : Fin n → Finset (Ls ⊕ Lc) := fun j =>
      Finset.univ.filter fun p => (⟨j, p⟩ : Σ _ : Fin n, Ls ⊕ Lc) ∈ A with hAj
    have hstep : ∀ j, D.IsFTGate (zpowMod Ubar (stairBit j a))
        (B j (Ψs j fun q => (R ⟨j, Sum.inl q⟩).1) (Ψc j fun q => (R ⟨j, Sum.inr q⟩).2))
        (s₀ j + (Aj j).toLeft.card + (Aj j).toRight.card) := by
      intro j
      refine (h j).faultProp _ _ _ _ _ (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
        (fun q hq => ?_)
      · rw [hR ⟨j, Sum.inl q⟩ (by simpa [hAj] using hq)]
        rfl
      · exact (Submodule.mem_prod.1 (hRA ⟨j, Sum.inl q⟩ (by simpa [hAj] using hq))).1
      · rw [hR ⟨j, Sum.inr q⟩ (by simpa [hAj] using hq)]
        rfl
      · exact (Submodule.mem_prod.1 (hRA ⟨j, Sum.inr q⟩ (by simpa [hAj] using hq))).2
    have hA : ∑ j, (Aj j).card = A.card := by
      rw [← Finset.card_sigma]
      congr 1
      ext ⟨j, p⟩
      simp [hAj]
    have hcard : ∑ j, (s₀ j + (Aj j).toLeft.card + (Aj j).toRight.card) =
        ∑ j, s₀ j + A.card := by
      simp only [add_assoc, Finset.card_toLeft_add_card_toRight, Finset.sum_add_distrib, hA]
    have hF := isFTGate_list_prod hstep
    rw [hcard, list_prod_zpowMod_stairBit hn Ubar a] at hF
    rw [stairML_apply]
    exact hF

end Stair

end MuxRound

/-! ### Rounds for a logical Clifford operator of a stabilizer code -/

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla StabProtocol.Multi.ShorPrepared
open MuxRound

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] [Nonempty ι]

/-- The locations of `n` teleported steps: those of the selection and of the correction of each
step. -/
abbrev StairLoc (n : ℕ) (ι : Type) : Type := Σ _ : Fin n, RSelLoc ι ⊕ ι

/-- One less than the number of cat qudits of a round with `n` steps: one for each location of
each step. -/
def stairCatSize (n : ℕ) (ι : Type) [Fintype ι] : ℕ := Fintype.card (StairLoc n ι) - 1

/-- The place of the cat qudits of a round with `n ≥ 1` steps: each controls the gate of one
location. -/
noncomputable def stairCatPlace (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] [Nonempty ι] :
    Fin (stairCatSize n ι + 1) ≃ StairLoc n ι :=
  (finCongr (Nat.sub_add_cancel
    (Fintype.card_pos_iff.2 ⟨⟨0, Sum.inr (Classical.arbitrary ι)⟩⟩))).trans
    (Fintype.equivFin _).symm

/-- **A branch of one round of the teleported measurement of a logical Clifford operator `Ū` of a
stabilizer code with a qudit cat state of dimension `r`**, in `n` teleported steps: for each step
the Kraus branches of the Shor preparations of its two ancilla pairs with verified cat states
(Theorem 13.1), the record of its spare pair, its Bell record and the faults of its body; the
branch of the verified cat state of the qudits, one for each location of each step; the faulty
locations with their operators; and the readout of the qudits. The qudit value `a` selects `Ū` in
step `j` when `j < a` and the identity otherwise. -/
structure StairRound {S : StabCode ι} {t : ℕ} (d : TeleData S lam κ t)
    (rd : ResetData S d.Ubar) (n r : ℕ) [NeZero r] where
  /-- The branches of the preparations of the encoded Bell pairs. -/
  p₀ : Fin n → VerAncBranch (bellState S) t
  /-- The branches of the preparations of the ancillas of the measured operator. -/
  p₁ : Fin n → VerAncBranch (cliffordAncState S d.Ubar) t
  /-- The records of the spare pairs. -/
  b : Fin n → Fin 2 × ι → F2
  /-- The records of the Bell measurements. -/
  mx : Fin n → ι → F2
  /-- The records of the Bell measurements. -/
  mz : Fin n → ι → F2
  /-- The fault paths of the bodies of the teleportations. -/
  Φ : Fin n → Finset (TeleLoc ι)
  /-- The operators of the bodies of the teleportations. -/
  Nb : Fin n → TeleLoc ι → Op3 ι
  /-- The operators of the bodies are faults on the fault paths. -/
  hNb : ∀ j, IsBodyFault (Φ j) (Nb j)
  /-- The branch of the verified cat state. -/
  cat : QuditVerifiedCat.QVerCat r (stairCatSize n ι)
  /-- The faulty locations. -/
  T : Finset (StairLoc n ι)
  /-- The operators of the locations, by the values of the cat qudit. -/
  Λ : StairLoc n ι → ZMod r → ZMod r → Op4 ι × Op3 ι
  /-- A fault-free location carries its selected gate. -/
  hΛ : ∀ p ∉ T, IsCleanAt
    (stairGate (fun _ => rselGate rd.W) (fun j => d.fcorr rd (b j) (mx j) (mz j)) p) (Λ p)
  /-- A faulty location carries operators of the location. -/
  hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ stairLoc rselLoc (fun i => corrLoc (Sum.inl i)) p
  /-- The readout of the cat qudits. -/
  m : StairLoc n ι → ZMod r

namespace StairRound

variable {S : StabCode ι} {t n r : ℕ} [NeZero r] {d : TeleData S lam κ t}
  {rd : ResetData S d.Ubar}

/-- The Kraus operator of the round, the cat state being verified by `t` rounds of checks. -/
noncomputable def op [NeZero n] (b : StairRound d rd n r) : Matrix (ι → F2) (ι → F2) ℂ :=
  roundOne (stairML (fun j => teleBil (b.mx j) (b.mz j) (b.Nb j))
      (fun j => (selLin (b.p₀ j).2.op (b.p₁ j).2.op (b.b j)).compMultilinearMap (rselML ι))
      fun _ => prodML ι (Op3 ι))
    b.Λ (QuditVerifiedCat.reindex (stairCatPlace n ι) (b.cat.state t)) b.m

/-- The reported value: the sum of the readouts of the cat qudits. -/
def outcome (b : StairRound d rd n r) : ZMod r := ∑ p, b.m p

/-- The faults of the round: those of the ancilla preparations and of the bodies of the steps,
of the cat state, and the faulty locations. -/
noncomputable def faults (b : StairRound d rd n r) : ℕ :=
  ∑ j, ((b.p₀ j).faults + (b.p₁ j).faults + (b.Φ j).card) + b.cat.faults t + b.T.card

/-- **A round of the teleported measurement of a logical Clifford operator `Ū` with `Ū^r = 1` is
a round of the measurement of `Ū`** (Lemma 13.5), for every stabilizer code, with `n ≥ r - 1`
steps and as many faults as the branch has. -/
theorem isMeasRound [NeZero n] (hpow : d.UL ^ r = 1) (hn : r ≤ n + 1) (b : StairRound d rd n r) :
    d.dec.IsMeasRound d.UL b.faults b.outcome b.op := by
  by_cases h : ∀ j, (b.p₀ j).faults ≤ t ∧ (b.p₁ j).faults ≤ t
  · have hζ := cliffordAncState_encodedGate_ne_zero d.F d.z
      (d.C : Matrix.unitaryGroup (lam → F2) ℂ).property
    have hst : ∀ j, MuxRound.IsMuxFT (r := 2) d.dec d.UL (teleBil (b.mx j) (b.mz j) (b.Nb j))
        ((selLin (b.p₀ j).2.op (b.p₁ j).2.op (b.b j)).compMultilinearMap (rselML ι))
        (prodML ι (Op3 ι)) (rselGate rd.W) (d.fcorr rd (b.b j) (b.mx j) (b.mz j)) rselLoc
        (fun i => corrLoc (Sum.inl i))
        ((b.p₀ j).faults + (b.p₁ j).faults + (b.Φ j).card) := fun j =>
      d.isMuxFT_fcorr rd (verShorPrep_op_mem_nearSpace (bellState_ne_zero S)
        (isStateHat_stateStab_bellState S) (b.p₀ j).1 (b.p₀ j).2 (h j).1)
        (verShorPrep_op_mem_nearSpace hζ (isStateHat_stateStab_cliffordAncState
          (implementsAction_encodedGate d.F d.z d.C) hζ) (b.p₁ j).1 (b.p₁ j).2 (h j).2)
        (b.b j) (b.mx j) (b.mz j) (b.hNb j)
    exact stair_isMeasRound hpow hn hst b.m
      (QuditVerifiedCat.reindex_mem_filterSpace (stairCatPlace n ι) (b.cat.mem_filterSpace t))
      b.hΛ b.hΛT
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [not_and_or] at hj
    have hle := Finset.single_le_sum
      (f := fun j => (b.p₀ j).faults + (b.p₁ j).faults + (b.Φ j).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    refine ⟨fun w hw => ?_, fun hs => ?_⟩ <;> simp only [faults] at * <;> omega

end StairRound

end Magic133Det
