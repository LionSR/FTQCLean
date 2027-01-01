/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.PrepHam

/-!
# Theorem 15.5 for a program that gives its outcomes with given amplitudes

Gottesman, Theorem 15.5 with Lemma 15.7 (Sections 15.8.2 and 15.8.3). Let the state `|0…0⟩` of the
qubits of a program be a combination of states on which the program gives the outcomes `o` with
certainty, for every fault path of a family `𝒢`. Then a simulation of the program by the gadgets of
a code, with the preparation of its qubits, gives the outcome `o` with a probability near the
squared modulus of the amplitude of `o` (`Kit.KSpec.CutSim.cutClose`). The argument is that of
`FTQCLean.FT.Generic.Stabilizer.PrepHam` for the program of a Clifford + `T` word, with a register
for every qubit of the program.

## Main definitions

* `Kit.KSpec.Performs`: a program that gives its outcomes with given amplitudes.
* `StabKit.initGood`: the good fault paths with the preparation of the qubits.

## Main statements

* `Kit.KSpec.block_mem_ops_of_injective`: the runs of a circuit on registers with one system each.
* `StabKit.cutClose_of_performs`: **the outcome distribution of a simulation.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 15.2, Theorem 15.5, Lemmas 15.6 and 15.7.
-/

open Finset Matrix

namespace HilbertMB

universe w

namespace Kit

open HilbertStrip CMCircuit Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] [Inhabited Lb] {A : Alphabet Lb}

section Injective

variable {lam : Type} [Fintype lam] [DecidableEq lam] {V Out : Type} [Fintype V] [DecidableEq V]

/-- **The blocks of the operators of the runs through a circuit on registers** with one system in
every register are combinations of runs through the given circuit, with the same faults. -/
theorem KSpec.block_mem_ops_of_injective (s : KSpec A Out) (e : s.B ↪ V × lam)
    (he : Function.Injective fun b => (e b).1) {F : Fin (s.n + 2) → Prop}
    (v : ∀ i, A.Ov (s.circ.prog.sh i)) : ∀ (l : List (Fin (s.n + 2))) (m : s.M),
      ∀ N ∈ (s.circ.prog.place e).data.ops F v l m, ∀ z z',
        block (splitAt e Lb) N z z' ∈ s.circ.prog.data.ops F v l m
  | [], m, N, hN, z, z' => by
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (show N ∈ (1 : Submodule ℂ _) from hN)
    have h1 : block (splitAt e Lb) (algebraMap ℂ (Matrix (V → lam → Lb) (V → lam → Lb) ℂ) c) z z' =
        (if z = z' then c else 0) • (1 : Matrix (s.B → Lb) (s.B → Lb) ℂ) := by
      ext x y
      simp only [block, submatrix_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hz : z = z' <;> by_cases hx : x = y <;> simp [hz, hx]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.one_le.1 (show (1 : Submodule ℂ _) ≤ 1 from le_rfl))
  | i :: l, m, N, hN, z, z' => by
    classical
    have hb : ∀ b, b ∈ s.circ.prog.blk i ↔ (e b).1 ∈ (s.circ.prog.place e).blk i := fun b => by
      refine ⟨fun h => (s.mem_blk_place_iff e).2 ⟨b, h, rfl⟩, fun h => ?_⟩
      obtain ⟨b', h1, h2⟩ := (s.mem_blk_place_iff e).1 h
      exact he h2 ▸ h1
    refine Submodule.mul_induction_on
      ((LocData.ops_cons (s.circ.prog.place e).data F v i l m).le hN)
      (fun N₁ hN₁ N₂ hN₂ => ?_) fun N₁ N₂ h₁ h₂ => Submodule.add_mem _ h₁ h₂
    refine (LocData.ops_cons s.circ.prog.data F v i l m).ge ?_
    rw [block_mul]
    exact Submodule.sum_mem _ fun z'' _ => Submodule.mul_mem_mul
      (block_mem_ops_of_injective s e he v l _ N₁ hN₁ z z'')
      (block_mem_locSp s.circ.prog e (fun _ => hb) m (v i) hN₂ z'' z')

end Injective

namespace KSpec

variable {Out : Type} [Fintype Out]

/-- **The program gives the outcomes `o` with the amplitudes `w o`** on the fault paths `𝒢`: the
state `|0…0⟩` of its qubits is a combination, with the coefficients `w o`, of images `U o |0…0⟩`
under isometries, and every run on a fault path in `𝒢` from `U o |0…0⟩` gives the outcome `o`. -/
def Performs (s : KSpec A Out) (w : Out → ℂ) (𝒢 : Set (Finset (Fin (s.n + 2)))) : Prop :=
  ∃ U : Out → Matrix (s.B → Lb) (s.B → Lb) ℂ, (∀ o, (U o)ᴴ * U o = 1) ∧
    (1 - ∑ o, w o • U o) *ᵥ Pi.single default 1 = 0 ∧
    ∀ Φ ∈ 𝒢, ∀ o v, ∀ N ∈ s.circ.prog.data.ops (· ∈ Φ) v (List.finRange (s.n + 2)) s.circ.m0,
      ∀ τ, (N *ᵥ (U o *ᵥ Pi.single default 1)) τ ≠ 0 →
        s.circ.read (s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0)
          (fun b => A.rdL (τ b)) = o

end KSpec

end Kit

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
  CoherentTower NonMarkovianModel Compile DistillTower CDist

variable {Out : Type}

/-- The state `|0…0⟩`. -/
theorem ket0_eq_single {X : Type} [Fintype X] :
    (Pi.single 0 1 : (X → F2) → ℂ) = Pi.single default 1 :=
  rfl

section Init

variable (s : KSpec (alph True fun _ => ()) Out)

/-- **The good fault paths of a program after the preparation of its qubits**: those without a
fault at the preparations and the Pauli locations after them, whose part in the program is in
`𝒢`. -/
def initGood (𝒢 : Set (Finset (Fin (s.n + 2)))) :
    Set (Finset (Fin ((initSpec (fun _ => ()) s).n + 2))) :=
  {Φ | Disjoint Φ (univ.filter fun i : Fin ((initSpec (fun _ => ()) s).n + 2) =>
      Fintype.card s.B ≤ i.val ∧ i.val < 3 * Fintype.card s.B) ∧ KSpec.tail Φ ∈ 𝒢}

variable {s}

/-- **The total amplitude of the other fault paths.** -/
theorem ampLE_initSpec {𝒢 : Set (Finset (Fin (s.n + 2)))} {q ω x : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω)
    (hx : 0 ≤ x)
    (h : AmpLE.{w} 𝒢 (fun j => if isInj (s.circ.prog.sh j) = true then ω else q) x) :
    AmpLE.{w} (L := Fin ((initSpec (fun _ => ()) s).n + 2)) (initGood s 𝒢)
      (fun j => if isInj ((initSpec (fun _ => ()) s).circ.prog.sh j) = true then ω else q)
      ((1 + q) ^ (2 * Fintype.card s.B) * (1 + x) - 1) := by
  classical
  let f : Fin (s.n + 2) ↪ Fin ((initSpec (fun _ : F2 => ()) s).n + 2) :=
    Function.Embedding.inr.trans (KSpec.locE (3 * Fintype.card s.B) s.n).symm.toEmbedding
  have hf : ∀ l, (f l).val = 3 * Fintype.card s.B + l.val := fun l => rfl
  set X : Finset (Fin ((initSpec (fun _ : F2 => ()) s).n + 2)) := univ.filter fun i =>
    Fintype.card s.B ≤ i.val ∧ i.val < 3 * Fintype.card s.B with hX
  have hXc : #X ≤ 2 * Fintype.card s.B := by
    have h2 : #X ≤ #(Finset.Ico (Fintype.card s.B) (3 * Fintype.card s.B)) :=
      card_le_card_of_injOn Fin.val (fun i hi => mem_coe.2 (Finset.mem_Ico.2 (mem_filter.1 hi).2))
        fun i _ j _ h => Fin.ext h
    rw [Nat.card_Ico] at h2
    omega
  have hρ : ∀ l : Fin ((initSpec (fun _ : F2 => ()) s).n + 2),
      0 ≤ if isInj ((initSpec (fun _ : F2 => ()) s).circ.prog.sh l) = true then ω else q :=
    fun l => by split_ifs <;> assumption
  have hb := h.extend f (X := X)
    (ρ' := fun j => if isInj ((initSpec (fun _ : F2 => ()) s).circ.prog.sh j) = true then ω else q)
    (fun x hx l hl => by
      have h2 := (mem_filter.1 hx).2.2
      rw [← hl, hf] at h2
      omega)
    hρ (fun l => congrArg (fun σ : SSh True => if isInj σ = true then ω else q)
      (sh_initSpec_inr s l))
  intro E _ _ W hW
  refine (hb E W hW).trans (sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) 1)
  refine (prod_le_prod₀ (fun x _ => add_nonneg zero_le_one (hρ x)) fun x hx => ?_).trans
    ((prod_const (1 + q)).le.trans (pow_le_pow_right₀ (by linarith) hXc))
  have h3 : isInj ((initSpec (fun _ : F2 => ()) s).circ.prog.sh x) = false := by
    have h4 := (mem_filter.1 hx).2.2
    rcases sh_initSpec_or s h4 with h5 | h5 <;> exact (congrArg isInj h5).trans rfl
  exact (congrArg (fun b : Bool => 1 + if b = true then ω else q) h3).trans_le le_rfl

/-- **The Pauli locations after the preparations do nothing** without faults. -/
theorem locSp_initQ_le_one (j : Fin (3 * Fintype.card s.B)) (hj : 2 * Fintype.card s.B ≤ j.val)
    (w) : (locSp (initQ (u := True) (fun _ : F2 => ()) s.B j).1 False
      (initQ (fun _ => ()) s.B j).2.2 w).map
        (liftA (initQ (fun _ => ()) s.B j).2.1).toLinearMap ≤
          (1 : Submodule ℂ (Matrix (s.B → F2) (s.B → F2) ℂ)) := by
  classical
  have key : ∀ (y : Σ σ : (alph True fun _ : F2 => ()).Sh,
      (Fin ((alph True fun _ : F2 => ()).ar σ) ↪ s.B) × (alph True fun _ : F2 => ()).P σ)
      (b : s.B), y = ⟨SSh.pauli, unary b, ((0 : F2), (0 : F2))⟩ → ∀ w,
        (locSp y.1 False y.2.2 w).map (liftA y.2.1).toLinearMap ≤
          (1 : Submodule ℂ (Matrix (s.B → F2) (s.B → F2) ℂ)) := by
    rintro _ b rfl w
    exact locSp_pauli_le_one b w
  refine key _ _ (initQ_pauli fun h => ?_) w
  have h1 : j.val / Fintype.card s.B = 1 := congrArg Fin.val h
  have h2 : 0 < Fintype.card s.B := Fintype.card_pos
  have h3 := (Nat.le_div_iff_mul_le h2).2 hj
  omega

variable {V lam : Type} [Fintype V] [DecidableEq V] [Fintype lam] [DecidableEq lam]
  {e : s.B ↪ V × lam} {𝒢 : Set (Finset (Fin (s.n + 2)))}
  {Φ : Finset (Fin ((initSpec (fun _ => ()) s).n + 2))}

/-- **The fault runs of the program with the preparation of its qubits** on a good fault path, with
an operator `U` after the preparation: at every basis state of the free places they are vectors
obtained from `U |0…0⟩` by fault runs of the program. -/
theorem slice_mem_of_initGood (he : Function.Injective fun b => (e b).1)
    (hΦ : Φ ∈ initGood s 𝒢) (U : Matrix (s.B → F2) (s.B → F2) ℂ)
    {ξ : ((initSpec (fun _ => ()) s).place e).circ.Rec × (V → lam → F2) → ℂ}
    (hξ : ξ ∈ ((initSpec (fun _ => ()) s).place e).circ.cutSpan (idleOp (splitAt e F2) U)
      (2 * Fintype.card s.B) Φ) (o : ((initSpec (fun _ => ()) s).place e).circ.Rec) :
    ∃ v : ∀ i, (alph True fun _ => ()).Ov (s.circ.prog.sh i), (∀ y : V → lam → F2,
      ((initSpec (fun _ => ()) s).place e).circ.readR (o, y) = s.circ.read
        (s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0)
          fun b => (alph True fun _ => ()).rdL (y (e b).1 (e b).2)) ∧
      ∀ z, slice (splitAt e F2) z (fun y => ξ (o, y)) ∈
        act (s.circ.prog.data.ops (· ∈ KSpec.tail Φ) v (List.finRange (s.n + 2)) s.circ.m0)
          (Submodule.span ℂ {U *ᵥ (Pi.single 0 1)}) := by
  classical
  have hN : 0 < Fintype.card s.B := Fintype.card_pos
  exact KSpec.slice_mem_of_cutSpan (s := s) (N := Fintype.card s.B)
    (Nat.le_mul_of_pos_left _ two_pos) (Nat.mul_le_mul_right _ (by omega))
    (act_ops_initSpec_le s) locSp_initQ_le_one
    (fun i hi => by
      by_contra h
      rw [not_or, not_lt, not_le] at h
      exact disjoint_left.1 hΦ.1 hi (mem_filter.2 ⟨mem_univ i, h⟩))
    (fun v i hi => by
      have h := (nxt_initSpec (s := s) (rdL := fun _ => ()) (c := 0) (by omega) (by omega)
        (i := i) (v := v) (by rwa [Nat.zero_mul])).1
      omega)
    (fun v i hi => (nxt_initSpec (s := s) (rdL := fun _ => ()) (c := 2) (by omega) (by omega)
      (i := i) (v := v) hi).1)
    (S' := fun v => s.circ.prog.data.ops (· ∈ KSpec.tail Φ) v (List.finRange (s.n + 2)) s.circ.m0)
    (fun v => KSpec.block_mem_ops_of_injective s e he v _ _) U hξ o

/-- **On the good fault paths an operator that maps the prepared state to zero leaves no fault
run.** -/
theorem init_eq_zero (he : Function.Injective fun b => (e b).1) (hΦ : Φ ∈ initGood s 𝒢)
    {U : Matrix (s.B → F2) (s.B → F2) ℂ} (hU : U *ᵥ (Pi.single 0 1) = 0)
    {ξ : ((initSpec (fun _ => ()) s).place e).circ.Rec × (V → lam → F2) → ℂ}
    (hξ : ξ ∈ ((initSpec (fun _ => ()) s).place e).circ.cutSpan (idleOp (splitAt e F2) U)
      (2 * Fintype.card s.B) Φ) : ξ = 0 := by
  funext ⟨o, y⟩
  obtain ⟨v, -, h⟩ := slice_mem_of_initGood he hΦ U hξ o
  have h1 := h (splitAt e F2 y).2
  rw [hU, Submodule.span_singleton_eq_bot.2 rfl] at h1
  have h2 : ∀ S : Submodule ℂ (Matrix (s.B → F2) (s.B → F2) ℂ), act S ⊥ ≤ ⊥ := fun S =>
    act_le.2 fun K _ x hx => by
      rw [(Submodule.mem_bot ℂ).1 hx, mulVec_zero]
      exact Submodule.zero_mem _
  exact (slice_split (splitAt e F2) (fun y => ξ (o, y)) y).symm.trans
    (congrFun ((Submodule.mem_bot ℂ).1 (h2 _ h1)) (splitAt e F2 y).1)

/-- **On the good fault paths the runs with an operator** after the preparation give the outcome `o`
if those of the program on the state that it maps `|0…0⟩` to do. -/
theorem init_good (he : Function.Injective fun b => (e b).1) (hΦ : Φ ∈ initGood s 𝒢) {o : Out}
    {U : Matrix (s.B → F2) (s.B → F2) ℂ}
    (h : ∀ Φ ∈ 𝒢, ∀ v, ∀ N ∈ s.circ.prog.data.ops (· ∈ Φ) v (List.finRange (s.n + 2)) s.circ.m0,
      ∀ τ, (N *ᵥ (U *ᵥ (Pi.single 0 1))) τ ≠ 0 →
        s.circ.read (s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0)
          (fun b => (alph True fun _ => ()).rdL (τ b)) = o)
    {ξ : ((initSpec (fun _ => ()) s).place e).circ.Rec × (V → lam → F2) → ℂ}
    (hξ : ξ ∈ ((initSpec (fun _ => ()) s).place e).circ.cutSpan (idleOp (splitAt e F2) U)
      (2 * Fintype.card s.B) Φ) (p)
    (hp : ((initSpec (fun _ => ()) s).place e).circ.readR p ≠ o) : ξ p = 0 := by
  obtain ⟨o', y⟩ := p
  obtain ⟨v, hv, h1⟩ := slice_mem_of_initGood he hΦ U hξ o'
  have key : act (s.circ.prog.data.ops (· ∈ KSpec.tail Φ) v (List.finRange (s.n + 2)) s.circ.m0)
      (Submodule.span ℂ {U *ᵥ (Pi.single 0 1)}) ≤ (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ)
        fun b => y (e b).1 (e b).2).ker := by
    refine act_le.2 fun N hN x hx => ?_
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearMap.mem_ker, mulVec_smul, map_smul, LinearMap.proj_apply]
    refine smul_eq_zero_of_right _ (by_contra fun h2 => hp ((hv y).trans ?_))
    exact h _ hΦ.2 v N hN _ h2
  exact (slice_split (splitAt e F2) (fun y => ξ (o', y)) y).symm.trans
    (key (h1 (splitAt e F2 y).2))

end Init

/-! ### The simulation -/

/-- **The outcome distribution of a simulation of a program with the preparation of its qubits**
(Gottesman, Theorem 15.5, eqs. (15.97)-(15.104)): `s` gives its outcomes with the amplitudes `w`,
and `s'` simulates it, on registers with one qubit each and with an operator between the preparation
and the program, for the rate `ω` at the preparations of the raw magic states and `q` at the other
locations. -/
theorem cutClose_of_performs [Fintype Out] [DecidableEq Out] {Lb' : Type} [Fintype Lb']
    [DecidableEq Lb'] {A' : Alphabet Lb'} {s : KSpec (alph True fun _ => ()) Out} {w : Out → ℂ}
    (hw : ∑ o, ‖w o‖ ^ 2 = 1) {𝒢 : Set (Finset (Fin (s.n + 2)))} (hs : s.Performs w 𝒢)
    {s' : KSpec A' Out} {k' k L : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {e : s.B ↪ V × Lam k L} (he : Function.Injective fun b => (e b).1) {p q ω y x ε : ℝ}
    (h : s'.CutSim.{w} k' (fun _ => p) (waitPlace (initSpec (fun _ => ()) s) e)
      ((towPlace (initSpec (fun _ => ()) s) L e).wcut (2 * Fintype.card s.B))
      fun j => if towInj k True (L + 1) ((waitPlace (initSpec (fun _ => ()) s) e).circ.prog.sh j) =
        true then ω else q)
    (hq : 0 ≤ q) (hω : 0 ≤ ω) (hy : 1 ≤ y)
    (hA : AmpLE.{w} 𝒢 (fun j => if isInj (s.circ.prog.sh j) = true then ω else q)
      ((1 + q) ^ (s.n + 2) * y - 1))
    (hxe : (1 + q) ^ ((3 * Fintype.card s.B + (s.n + 2)) * Fintype.card s.B +
      (2 * Fintype.card s.B + (s.n + 2))) * y - 1 = x) (hx : x * (2 + 3 * x) ≤ ε) :
    s'.circ.CutClose.{w} k' p (fun o => ‖w o‖ ^ 2) ε := by
  have h1 : ∀ N : ℕ, 1 ≤ (1 + q) ^ N * y := fun N =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hy
  have hA1 := ampLE_initSpec.{w} hq hω (sub_nonneg.2 (h1 _)) hA
  rw [add_sub_cancel, ← mul_assoc (_ ^ _) (_ ^ _), ← pow_add] at hA1
  have hA2 := ampLE_waitPlace.{w} (s := initSpec (fun _ => ()) s) (e := e) hω hq
    (sub_nonneg.2 (h1 _)) hA1
  have h2 : ((initSpec (fun _ : F2 => ()) s).n + 2) * Fintype.card (initSpec (fun _ => ()) s).B =
    (3 * Fintype.card s.B + (s.n + 2)) * Fintype.card s.B := rfl
  rw [add_sub_cancel, ← mul_assoc (_ ^ _) (_ ^ _), ← pow_add, h2, hxe] at hA2
  obtain ⟨U, hU, hU0, hUg⟩ := hs
  rw [← ket0_eq_single] at hU0
  have h4 := h.cutClose hA2 (U := fun o => idleOp (splitAt e F2) (U o))
    (fun o => idleOp_isometry (splitAt e F2) (hU o)) hw
    (fun Φ hΦ ξ hξ => eq_zero_of_waitPlace hΦ hξ fun Φ hΦ ξ hξ => ?_)
    (fun o Φ hΦ ξ hξ => eq_zero_of_waitPlace_of_readR_ne hΦ hξ fun Φ hΦ ξ hξ p hp =>
      init_good he hΦ (fun Φ hΦ v N hN τ hτ =>
        hUg Φ hΦ o v N hN τ (by rwa [← ket0_eq_single])) hξ p hp)
  · exact h4.of_statDist_le fun P hP => hP.trans hx
  · refine init_eq_zero he hΦ hU0 ((congrArg (fun U' => ξ ∈
      (towPlace (initSpec (fun _ => ()) s) L e).circ.cutSpan U' (2 * Fintype.card s.B) Φ) ?_).mp hξ)
    exact (idleOp_one_sub_sum (splitAt e F2) w U).symm

/-- **The first location on a register** is a Pauli location, from the beginning and from the first
location of the program on. -/
theorem firstIn_waitPlace_init (s : KSpec (alph True fun _ => ()) Out) {k L : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (e : s.B ↪ V × Lam k L) :
    (waitPlace (initSpec (fun _ => ()) s) e).circ.FirstIn (towPauli k True (L + 1)) 0 ∧
      (waitPlace (initSpec (fun _ => ()) s) e).circ.FirstIn (towPauli k True (L + 1))
        ((towPlace (initSpec (fun _ => ()) s) L e).wcut (2 * Fintype.card s.B)) := by
  have hf := fun {c : ℕ} (hc : c < 3) (hc' : c ≠ 1) =>
    firstIn_initSpec (rdL := fun _ : F2 => ()) (s := s) (e := e) hc hc'
  exact ⟨(congrArg (ACircuit.FirstIn _ _) (KSpec.wcut_zero _)).mp (firstIn_waitPlace
    ((congrArg (ACircuit.FirstIn _ _) (Nat.zero_mul _)).mp (hf (c := 0) (by omega) (by omega)))
      fun _ h => h), firstIn_waitPlace (hf (c := 2) (by omega) (by omega)) fun _ h => h⟩

end StabKit

end HilbertMB
