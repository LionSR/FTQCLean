/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.RenewTrace
import FTQCLean.FT.Generic.Kit.UnivDistill
import FTQCLean.FT.Universal.AnyInput

/-!
# A new system for every use between two resets

A circuit may reset an ancilla many times: every reset starts a new use of the system, which has
nothing to do with the earlier ones. In a simulation it is convenient to give every use a system of
its own, so that no system waits between two uses (Gottesman, Section 15.2.2: the ancillas that
move a qubit along a line are used again for the next gate).

For a circuit `s` over an alphabet and a set of its locations that are resets, `KSpec.renew` is the
circuit in which a system is replaced by a new one, in the state `|0⟩`, at every marked reset.
Under block-local noise that does not touch the marked resets the two circuits have the same
outcome distributions, so the new circuit tolerates the fragile faults that the old one tolerates.

## Main definitions

* `Kit.Alphabet.IsReset`: a shape whose instrument prepares the systems in `|0⟩`.
* `Kit.KSpec.renew`: the circuit with a new system for every use between two marked resets.

## Main statements

* `Kit.KSpec.exists_real_renew`: every realization of the new circuit has the outcome distribution
  of a realization of the old one with the same faults.
* `Kit.KSpec.FragTol.renew`: **the new circuit tolerates what the old one tolerates**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.3, Sections 13.5, 15.2.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace Kit

/-! ### Untouched systems -/

section Untouched

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Inhabited Lb] [Fintype M] [DecidableEq M] {C : CMCircuit n (B → Lb) M Out}
  {blk : Fin (n + 2) → Finset B}

/-- **A system no location has acted on is in `|0⟩`**, in every realization with block-local
faults of a circuit that starts with all systems in `|0⟩`. -/
theorem state_eq_zero_of_untouched (hin : C.input = Pi.single (fun _ => default) 1) {Eb : Type}
    [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (n + 2))}
    (r : C.ViewLocalRealization blk Eb F) {y : B} :
    ∀ (t : ℕ), (∀ i, i.val < t → y ∉ blk i) → ∀ m a b, (a.1 y ≠ default ∨ b.1 y ≠ default) →
      r.toRealization.state t m a b = 0
  | 0, _, m, a, b, h => by
    refine (congrFun (congrFun (CMCircuit.ViewRealization.state_zero r.toViewRealization m)
      a) b).trans ?_
    refine (congrFun (congrFun (Pi.single_apply C.m0 (C.inState ⊗ₖ r.env) (m : M)) a) b).trans ?_
    split_ifs
    · rw [kroneckerMap_apply, CMCircuit.inState, vecMulVec_apply, hin, Pi.star_apply]
      rcases h with h | h
      · rw [Pi.single_eq_of_ne (fun e => h (congrFun e y)), zero_mul, zero_mul]
      · rw [Pi.single_eq_of_ne (M := fun _ => ℂ) (i := fun _ => default) (i' := b.1)
          (fun e => h (congrFun e y)), star_zero, mul_zero, zero_mul]
    · rfl
  | t + 1, hy, m', a, b, h => by
    have ih := state_eq_zero_of_untouched hin r t fun i hi => hy i (hi.trans (Nat.lt_succ_self t))
    by_cases ht : t < n + 2
    · refine (congrFun (congrFun (CMCircuit.ViewRealization.state_succ_of_lt
        r.toViewRealization ht m') a) b).trans ?_
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs
      · have hN := r.loc_local ⟨t, ht⟩ m k
        have hy' := hy ⟨t, ht⟩ (Nat.lt_succ_self t)
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_eq_zero fun z' _ => ?_
        rw [conjTranspose_apply]
        rcases h with h | h
        · by_cases hz : a.1 y = z'.1 y
          · rw [ih m z' z (Or.inl (hz ▸ h)), mul_zero, zero_mul]
          · rw [Renew.apply_eq_zero hN hy' (Or.inl hz), zero_mul, zero_mul]
        · by_cases hz : b.1 y = z.1 y
          · rw [ih m z' z (Or.inr (hz ▸ h)), mul_zero, zero_mul]
          · rw [Renew.apply_eq_zero hN hy' (Or.inl hz), star_zero, mul_zero]
      · rfl
    · exact (congrFun (congrFun (congrFun (CMCircuit.ViewRealization.state_succ_of_le
        r.toViewRealization (Nat.not_lt.1 ht)) m') a) b).trans (ih m' a b h)

end Untouched

/-! ### The circuit with a new system for every use -/

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] [Inhabited Lb] {A : Alphabet Lb} {Out : Type}

/-- **A reset** (Gottesman, Definition 10.1: a preparation location): whatever the parameter and
the outcome, the systems of the location are left in `|0⟩`, and the outcome is not visible. -/
structure Alphabet.IsReset (A : Alphabet Lb) (σ : A.Sh) : Prop where
  /-- The systems are left in `|0⟩`. -/
  gate : ∀ p o x y, x ≠ (fun _ => default) → A.gate σ p o x y = 0
  /-- The outcome is not visible. -/
  vis : ∀ o o', A.vis σ o = A.vis σ o'

namespace ACircuit

variable {n : ℕ} {B M : Type} [Fintype B] [DecidableEq B]

/-- The number of marked locations on the system `b` before the position `t`. -/
def uses (C : ACircuit A n B M Out) (rs : Fin (n + 2) → Bool) (t : ℕ) (b : B) : Fin (n + 3) :=
  ⟨#{i : Fin (n + 2) | i.val < t ∧ rs i = true ∧ b ∈ C.prog.blk i},
    Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp))⟩

/-- **The circuit with a new system for every use** (Gottesman, Section 15.2.2): the system `(b, u)`
is the system `b` of `C` between its marked locations number `u` and `u + 1`. All systems start in
`|0⟩`, and the final readout is that of the last uses. -/
noncomputable def renew (C : ACircuit A n B M Out) (rs : Fin (n + 2) → Bool) :
    ACircuit A n (B × Fin (n + 3)) M Out where
  prog :=
    { sh := C.prog.sh
      pos := fun i => (C.prog.pos i).trans (Renew.cur (C.uses rs (i + 1)))
      sel := C.prog.sel
      upd := C.prog.upd }
  input := Pi.single (fun _ => default) 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  m0 := C.m0
  read m r := C.read m fun b => r (b, C.uses rs (n + 2) b)

variable (C : ACircuit A n B M Out) (rs : Fin (n + 2) → Bool)

omit [Inhabited Lb] in
theorem uses_val (t : ℕ) (b : B) : (C.uses rs t b).val =
    #{i : Fin (n + 2) | i.val < t ∧ rs i = true ∧ b ∈ C.prog.blk i} := rfl

omit [Inhabited Lb] in
theorem uses_mono {t t' : ℕ} (h : t ≤ t') (b : B) : C.uses rs t b ≤ C.uses rs t' b := by
  rw [Fin.le_def, uses_val, uses_val]
  refine card_le_card fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact ⟨hi.1.trans_le h, hi.2⟩

variable {C rs}

omit [Inhabited Lb] in
/-- A location that is not marked, or does not act on a system, does not change its use. -/
theorem uses_succ_of_not {i : Fin (n + 2)} {b : B} (h : ¬ (rs i = true ∧ b ∈ C.prog.blk i)) :
    C.uses rs (i + 1) b = C.uses rs i b := by
  rw [Fin.ext_iff, uses_val, uses_val]
  refine congrArg card (filter_congr fun k _ => ⟨?_, ?_⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨lt_of_le_of_ne (Nat.lt_succ_iff.1 h1) fun e => h ?_, h2⟩
    rw [← Fin.ext e]
    exact h2
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans (Nat.lt_succ_self _), h2⟩

omit [Inhabited Lb] in
/-- A marked location starts a new use of its systems. -/
theorem uses_lt_uses_succ {i : Fin (n + 2)} {b : B} (h : rs i = true) (hb : b ∈ C.prog.blk i) :
    C.uses rs i b < C.uses rs (i + 1) b := by
  rw [Fin.lt_def, uses_val, uses_val]
  refine card_lt_card ⟨fun k hk => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans (Nat.lt_succ_self _), hk.2⟩
  · have := hs (mem_filter.2 ⟨mem_univ i, Nat.lt_succ_self _, h, hb⟩)
    simp only [mem_filter, mem_univ, true_and] at this
    exact lt_irrefl _ this.1

/-- The systems of a location of the new circuit: the current uses of the systems of the
location. -/
theorem mem_blk_renew {i : Fin (n + 2)} {y : B × Fin (n + 3)} :
    y ∈ (C.renew rs).prog.blk i ↔ y.1 ∈ C.prog.blk i ∧ y.2 = C.uses rs (i + 1) y.1 := by
  constructor
  · intro h
    obtain ⟨c, -, rfl⟩ := mem_map.1 h
    exact ⟨mem_map_of_mem _ (mem_univ c), rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨c, -, hc⟩ := mem_map.1 h1
    exact mem_map.2 ⟨c, mem_univ c, Prod.ext hc ((congrArg _ hc).trans h2.symm)⟩

/-- The gates of the new circuit are those of the old one on the current uses. -/
theorem gate_renew (i : Fin (n + 2)) (m : M) (o : A.O (C.prog.sh i)) :
    (C.renew rs).cm.gate i m o = lift (Renew.cur (C.uses rs (i + 1))) (C.cm.gate i m o) :=
  lift_trans _ _ _

variable [DecidableEq M]

/-- **One location of the old circuit from the location of the new one**: a location of the same
kind, ideal if the location of the new circuit is, block-local, and acting on the state of the
current uses as the location of the new circuit acts. -/
theorem exists_renew_loc (hrs : ∀ i, rs i = true → A.IsReset (C.prog.sh i))
    {F : Finset (Fin (n + 2))} (hF : ∀ i ∈ F, rs i = false) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb]
    (r : (C.renew rs).cm.ViewLocalRealization (C.renew rs).layout.blk Eb F)
    (j : Fin (n + 2)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (op : (C.cm.O j → Matrix (B → Lb) (B → Lb) ℂ) → I →
        Matrix ((B → Lb) × (B → Fin (n + 3) → Eb)) ((B → Lb) × (B → Fin (n + 3) → Eb)) ℂ)
      (outc : (C.cm.O j → Matrix (B → Lb) (B → Lb) ℂ) → I → C.cm.O j),
      (∀ m, ∑ k, (op (C.cm.gate j m) k)ᴴ * op (C.cm.gate j m) k = 1) ∧
      (j ∉ F → ∀ m, IdealCM (C.cm.gateK j m) ⟨I, op (C.cm.gate j m)⟩
        (outc (C.cm.gate j m))) ∧
      (∀ m k, IsBlockLocal (op (C.cm.gate j m) k) (C.layout.blk j)) ∧
      ∀ m m' ρ, (rs j = true → Renew.Fresh (C.prog.blk j) (C.uses rs (j + 1)) ρ) →
        Renew.tr (C.uses rs (j + 1)) (∑ k,
          if (C.renew rs).cm.upd j m (r.outc j ((C.renew rs).cm.gate j m) k) = m' then
            r.op j ((C.renew rs).cm.gate j m) k * ρ *
              (r.op j ((C.renew rs).cm.gate j m) k)ᴴ else 0) =
        ∑ k, if C.cm.upd j m (outc (C.cm.gate j m) k) = m' then
          op (C.cm.gate j m) k * Renew.tr (C.uses rs j) ρ *
            (op (C.cm.gate j m) k)ᴴ else 0 := by
  let c := C.uses rs (j + 1)
  let up : (C.cm.O j → Matrix (B → Lb) (B → Lb) ℂ) →
      (C.renew rs).cm.O j → Matrix ((B × Fin (n + 3)) → Lb) ((B × Fin (n + 3)) → Lb) ℂ :=
    fun g o => lift (Renew.cur c) (g o)
  have hup : ∀ m, up (C.cm.gate j m) = (C.renew rs).cm.gate j m := fun m =>
    funext fun o => (gate_renew (C := C) (rs := rs) j m o).symm
  have hblk : (C.renew rs).layout.blk j = (C.prog.blk j).map (Renew.cur c) :=
    (Finset.map_map _ _ _).symm
  have hloc : ∀ m k, IsBlockLocal (r.op j ((C.renew rs).cm.gate j m) k)
      ((C.prog.blk j).map (Renew.cur c)) := fun m k => hblk ▸ r.loc_local j m k
  have hS : ∀ y ∈ (C.prog.blk j).map (Renew.cur c), y.2 = c y.1 := fun y hy => by
    obtain ⟨x, -, rfl⟩ := mem_map.1 hy
    rfl
  cases hj : rs j with
  | false =>
    have hc : c = C.uses rs j := funext fun b => uses_succ_of_not (by simp [hj])
    refine ⟨r.I j, inferInstance, inferInstance, fun g k => Renew.keep c (r.op j (up g) k),
      fun g k => r.outc j (up g) k, fun m => ?_, fun hjF m => ?_, fun m k => ?_,
      fun m m' ρ _ => ?_⟩
    · simp only [hup]
      exact Renew.sum_keep (hloc m) hS (r.tp j m)
    · obtain ⟨Ae, h1, h2⟩ := r.ideal j hjF m
      let e : (B → Fin (n + 3) → Eb) ≃ (B × Fin (n + 3) → Eb) := (Equiv.curry _ _ _).symm
      classical
      have h : IdealCM (C.cm.gateK j m)
          ⟨r.I j, fun k => Renew.keep c (r.op j ((C.renew rs).cm.gate j m) k)⟩
          fun k => r.outc j ((C.renew rs).cm.gate j m) k := by
        refine ⟨fun k => (Ae k).submatrix e e, fun k => ?_, fun a => ?_⟩
        · have h3 : r.op j ((C.renew rs).cm.gate j m) k = lift (Renew.cur c)
              (C.cm.gate j m (r.outc j ((C.renew rs).cm.gate j m) k)) ⊗ₖ Ae k :=
            (h1 k).trans (congrArg (· ⊗ₖ Ae k) (gate_renew (C := C) (rs := rs) j m _))
          exact (congrArg (Renew.keep c) h3).trans (Renew.keep_kronecker _ _ _)
        · have h3 : (∑ k with r.outc j ((C.renew rs).cm.gate j m) k = a,
              (Ae k)ᴴ * Ae k).submatrix e e = 1 :=
            (congrArg (fun N : Matrix (B × Fin (n + 3) → Eb) (B × Fin (n + 3) → Eb) ℂ =>
              N.submatrix e e) (h2 a)).trans (submatrix_one_equiv e)
          rw [← h3]
          ext x y
          simp only [Matrix.sum_apply, submatrix_apply]
          exact Finset.sum_congr rfl fun k _ =>
            congrFun (congrFun (submatrix_mul_equiv (Ae k)ᴴ (Ae k) e e e) x) y
      change IdealCM (C.cm.gateK j m) ⟨r.I j, fun k => Renew.keep c (r.op j (up (C.cm.gate j m)) k)⟩
        fun k => r.outc j (up (C.cm.gate j m)) k
      rw [hup]
      exact h
    · simp only [hup]
      exact Renew.isBlockLocal_keep (hloc m k)
    · simp only [hup]
      rw [Renew.tr_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Renew.tr c (if C.cm.upd j m _ = m' then _ else _) = _
      split_ifs
      · rw [Renew.tr_conj (hloc m k) hS, ← hc]
      · exact Renew.tr_zero _
  | true =>
    have hR := hrs j hj
    have hjF : j ∉ F := fun h => by simp [hF j h] at hj
    let G : ∀ m, C.cm.O j → Matrix (Fin (A.ar (C.prog.sh j)) → Lb)
      (Fin (A.ar (C.prog.sh j)) → Lb) ℂ := fun m => A.gate _ (C.prog.sel j m)
    have hG0 : ∀ m o x y, x ≠ (fun _ => default) → G m o x y = 0 := fun m => hR.gate _
    have hG : ∀ m, ∑ o, (G m o)ᴴ * G m o = 1 := fun m => (A.gate_proj _ (C.prog.sel j m)).tp
    have h1 : ∀ x, (∀ a, C.prog.pos j a ≠ x) → c x = C.uses rs j x := fun x hx =>
      uses_succ_of_not fun h => by
        obtain ⟨a, -, ha⟩ := mem_map.1 h.2
        exact hx a ha
    have h2 : ∀ a, c (C.prog.pos j a) ≠ C.uses rs j (C.prog.pos j a) := fun a =>
      (uses_lt_uses_succ hj (mem_map_of_mem _ (mem_univ a))).ne'
    choose Ae hop hA using fun m => r.ideal j hjF m
    have hop' : ∀ m k, r.op j ((C.renew rs).cm.gate j m) k = lift (Renew.cur c)
        (lift (C.prog.pos j) (G m (r.outc j ((C.renew rs).cm.gate j m) k))) ⊗ₖ Ae m k :=
      fun m k => (hop m k).trans (congrArg (· ⊗ₖ Ae m k) (gate_renew (C := C) (rs := rs) j m _))
    have hid : ∀ m, IdealCM (C.cm.gateK j m)
        ⟨C.cm.O j × r.I j, fun k => C.cm.gate j m k.1 ⊗ₖ
          Renew.sl (r.op j (up (C.cm.gate j m)) k.2)⟩ Prod.fst := fun m => by
      classical
      refine ⟨fun k => Renew.sl (r.op j (up (C.cm.gate j m)) k.2), fun _ => rfl, fun a => ?_⟩
      rw [hup, ← Renew.sum_sl (hG0 m) (hG m) (hop' m) fun a => by convert hA m a; exact Iff.rfl,
        Finset.sum_filter]
      change ∑ k : C.cm.O j × r.I j, (if k.1 = a then _ else _) = _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_eq_single (a : C.cm.O j)
        (fun x _ hx => ite_eq_right hx) fun h => absurd (mem_univ _) h).trans (ite_eq_left rfl)
    refine ⟨C.cm.O j × r.I j, inferInstance, inferInstance,
      fun g k => g k.1 ⊗ₖ Renew.sl (r.op j (up g) k.2), fun _ k => k.1,
      fun m => (hid m).idealOn.isTP (C.cm.gate_proj j m).tp, fun _ m => hid m, fun m k => ?_,
      fun m m' ρ hρ => ?_⟩
    · exact isBlockLocal_kronecker (isSupportedOn_lift _ _) (Renew.isSupportedOn_sl
        (N := r.op j (up (C.cm.gate j m)) k.2) (c' := c) ((hup m) ▸ hloc m k.2))
    · simp only [hup]
      have hu : ∀ o o', C.cm.upd j m o = C.cm.upd j m o' := fun o o' =>
        congrArg (C.prog.upd j m) (hR.vis o o')
      obtain ⟨o₀⟩ : Nonempty (C.cm.O j) := by
        by_contra he
        rw [not_nonempty_iff] at he
        have h3 := congrFun (congrFun (hG m) fun _ => default) fun _ => default
        rw [Fintype.sum_empty, Matrix.one_apply_eq] at h3
        exact zero_ne_one h3
      have e1 : ∀ k, (C.renew rs).cm.upd j m (r.outc j ((C.renew rs).cm.gate j m) k) =
          C.cm.upd j m o₀ := fun k => hu _ _
      have e2 : ∀ k : C.cm.O j × r.I j, C.cm.upd j m k.1 = C.cm.upd j m o₀ :=
        fun k => hu _ _
      simp only [e1, e2]
      split_ifs
      · exact Renew.tr_reset_loc (hG0 m) (hG m) h1 h2 (hop' m) (hloc m) (hρ rfl)
      · simp only [Finset.sum_const_zero]
        exact Renew.tr_zero _

/-- **Every realization of the circuit with a new system for every use has the outcome distribution
of a realization of the circuit**, with the same faults, if the marked locations are resets without
fault. -/
theorem exists_real_renew [Fintype M] [DecidableEq Out]
    (hin : C.input = Pi.single (fun _ => default) 1)
    (hrs : ∀ i, rs i = true → A.IsReset (C.prog.sh i)) {F : Finset (Fin (n + 2))}
    (hF : ∀ i ∈ F, rs i = false)
    (r : (C.renew rs).cm.AnyViewRealization (C.renew rs).layout.blk F) :
    ∃ r' : C.cm.AnyViewRealization C.layout.blk F,
      r'.real.toViewRealization.out = r.real.toViewRealization.out := by
  obtain ⟨Eb, r⟩ := r
  choose I fI dI op outc htp hid hloc hstep using exists_renew_loc hrs hF r
  let e : (B → Fin (n + 3) → Eb) ≃ (B × Fin (n + 3) → Eb) := (Equiv.curry _ _ _).symm
  let r' : C.cm.ViewLocalRealization C.layout.blk (Fin (n + 3) → Eb) F :=
    { env := r.env.submatrix e e
      env_psd := r.env_psd.submatrix e
      env_trace := by rw [trace_submatrix_equiv]; exact r.env_trace
      I := I
      op := op
      outc := outc
      tp := htp
      ideal := hid
      loc_local := hloc }
  have key : ∀ t, t ≤ n + 2 → ∀ m, r'.toRealization.state t m =
      Renew.tr (C.uses rs t) (r.toRealization.state t m) := by
    intro t
    induction t with
    | zero =>
      intro _ m
      refine ((CMCircuit.ViewRealization.state_zero r'.toViewRealization m).trans
        (Pi.single_apply C.m0 (C.cm.inState ⊗ₖ r'.env) (m : M))).trans (Eq.trans ?_
          (congrArg (Renew.tr _) ((CMCircuit.ViewRealization.state_zero r.toViewRealization m).trans
            (Pi.single_apply C.m0 ((C.renew rs).cm.inState ⊗ₖ r.env) (m : M))).symm))
      split_ifs
      · refine Eq.trans ?_ (Renew.tr_input _ r.env).symm
        change vecMulVec C.input (star C.input) ⊗ₖ _ = _
        rw [hin]
      · exact (Renew.tr_zero _).symm
    | succ t ih =>
      intro ht m'
      have ht' : t < n + 2 := ht
      refine (CMCircuit.ViewRealization.state_succ_of_lt r'.toViewRealization ht' m').trans
        (Eq.trans ?_ (congrArg (Renew.tr _)
          (CMCircuit.ViewRealization.state_succ_of_lt r.toViewRealization ht' m').symm))
      rw [Renew.tr_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih ht'.le m]
      refine (hstep ⟨t, ht'⟩ m m' (r.toRealization.state t m) fun hj a b ⟨x, hx, hab⟩ => ?_).symm
      refine state_eq_zero_of_untouched rfl r t (y := (x, C.uses rs (t + 1) x))
        (fun i hi hy => ?_) m a b hab
      have h1 := (mem_blk_renew.1 hy).2
      have h2 : C.uses rs t x < C.uses rs (t + 1) x :=
        uses_lt_uses_succ (i := ⟨t, ht'⟩) hj hx
      have h3 : C.uses rs (i + 1) x ≤ C.uses rs t x := C.uses_mono rs hi x
      exact absurd (h2.trans_le (h1.le.trans h3)) (lt_irrefl _)
  refine ⟨⟨Fin (n + 3) → Eb, r'⟩, funext fun o => ?_⟩
  refine Finset.sum_congr rfl fun (m : M) _ => ?_
  change ∑ σ with C.read m (A.rdL ∘ σ) = o, ∑ x : B → Fin (n + 3) → Eb,
      (r'.toRealization.state (n + 2) m (σ, x) (σ, x)).re =
    ∑ ν with C.read m (fun b => A.rdL (ν (b, C.uses rs (n + 2) b))) = o,
      ∑ x : B × Fin (n + 3) → Eb, (r.toRealization.state (n + 2) m (ν, x) (ν, x)).re
  rw [key _ le_rfl m]
  exact Renew.sum_tr_diag _ (fun σ => C.read m (A.rdL ∘ σ) = o) _

end ACircuit

/-- **The circuit with a new system for every use**: `ACircuit.renew`. -/
noncomputable def KSpec.renew (s : KSpec A Out) (rs : Fin (s.n + 2) → Bool) : KSpec A Out where
  n := s.n
  B := s.B × Fin (s.n + 3)
  M := s.M
  circ := s.circ.renew rs

variable [Fintype Out] [DecidableEq Out]

omit [DecidableEq Out] in
/-- **Noise confined to the locations of a kind transfers along realizations**: if every realization
of `N'` with faults of the kind only has the outcome distribution of one of `N` with the same
faults, noise on `N'` confined to the locations of the kind is tolerated as noise on `N` is. -/
theorem _root_.NoisyCircuit.KindTol.statDist_le_of_confined {n : ℕ}
    {N N' : NoisyCircuit.{0, 0, 1} (Fin n) Out} {kind : Fin n → Bool} {x η : ℝ} {τ : Out → ℝ}
    (h : N.KindTol kind x η τ)
    (hN : ∀ F : Finset (Fin n), (∀ i ∈ F, kind i = true) → ∀ r : N'.Real F,
      ∃ r' : N.Real F, N.out r' = N'.out r) {I : Type} [Fintype I] (ν : AdvNoise N' I)
    (hpath : ∀ i, ∀ L ∈ ν.path i, kind L = true) (hν : ∀ L, kind L = true → ν.rate L ≤ x) :
    statDist ν.out τ ≤ η := by
  choose real hreal using fun i => hN _ (hpath i) (ν.real i)
  let ν' : AdvNoise N I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := real
      rate := fun L => if kind L = true then ν.rate L else 0
      sum_superset_le := fun T => by
        by_cases hT : ∀ L ∈ T, kind L = true
        · rw [Finset.prod_congr rfl fun L hL => ite_eq_left (hT L hL)]
          exact ν.sum_superset_le T
        · push Not at hT
          obtain ⟨L, hL, hL'⟩ := hT
          rw [Finset.prod_eq_zero hL (ite_eq_right hL'), Finset.filter_eq_empty_iff.mpr]
          · exact Finset.sum_empty.le
          · exact fun i _ hi => hL' (hpath i L (hi hL)) }
  have ho : ν'.out = ν.out := funext fun o =>
    Finset.sum_congr rfl fun i _ => congrArg (ν.w i * ·) (congrFun (hreal i) o)
  rw [← ho]
  refine (h I 0 le_rfl ν' fun L => ?_).trans_eq (by rw [mul_zero, zero_add])
  change (if _ then _ else _) ≤ _
  split_ifs with hL
  · exact hν L hL
  · exact le_rfl

/-- **The circuit with a new system for every use tolerates the fragile faults the circuit
tolerates** (Gottesman, Sections 13.5, 15.2.2), if the marked locations are resets that are not
fragile. -/
theorem KSpec.FragTol.renew {s : KSpec A Out} {rs : Fin (s.n + 2) → Bool} {fr : A.Sh → Bool}
    {x η : ℝ} {τ : Out → ℝ} (h : s.FragTol fr x η τ)
    (hin : s.circ.input = Pi.single (fun _ => default) 1)
    (hrs : ∀ i, rs i = true → A.IsReset (s.circ.prog.sh i))
    (hfr : ∀ i, rs i = true → fr (s.circ.prog.sh i) = false) : (s.renew rs).FragTol fr x η τ :=
  NoisyCircuit.KindTol.of_forall_confined (n := (s.renew rs).n + 2) ⟨Unit,
    CMCircuit.trivialViewLocalRealization (gateLocal (s.renew rs).circ) Unit fun _ => ()⟩
      fun I _ ν hpath hν =>
    NoisyCircuit.KindTol.statDist_le_of_confined (N := s.noisy) (N' := (s.renew rs).noisy)
      (n := s.n + 2) h (fun _ hF r => ACircuit.exists_real_renew hin hrs (fun i hi => by
        by_contra hr
        have h1 := hF i hi
        rw [hfr i (by simpa using hr)] at h1
        exact Bool.noConfusion h1) r) ν hpath hν

end Kit

end HilbertMB
