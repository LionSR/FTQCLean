/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.MeasDecode
import FTQCLean.FT.Generic.Steane.Bridge
import FTQCLean.FT.Generic.Steane.Code
import FTQCLean.FT.Generic.Steane.Inj
import FTQCLean.FT.Generic.Kit.UnivTower
import FTQCLean.FT.Generic.Scheduling.RegisterAlphabet
import FTQCLean.FT.MeasurementFree.General.Measured.Programs

/-!
# Gadget tables on systems grouped into registers (Definitions 10.5, 10.10, 10.11)

A code with several logical qubits encodes a register of qubits. To encode its physical qubits
again in such a code, they have to be grouped into registers, and then the locations of the lower
level are locations on registers: a fault may be any operator on all the systems of the registers
of the location. This file groups the systems of a gadget table into registers and gives the
condition under which the table stays fault tolerant.

## Main definitions

* `Kit.Prog.regroup f`: a program on the systems `V'` as a program on registers `V` with the
  systems `Λ`, along a bijection `f : V' ≃ V × Λ`.
* `Kit.regroup e`: a gadget table over the alphabet `A` as a table over the alphabet `A.reg Λ`.
* `Kit.IsFTFOn p`: the table is fault tolerant when a fault of a location is any operator on the
  systems that `p` maps to the images of the systems of the location.

## Main statements

* `Kit.IsFTFOn.isFTF`: if every system is a register of its own, this is fault tolerance.
* `Kit.IsFTFOn.regroup`, `Kit.IsFTFOn.isFTF_regroup`: a table that is fault tolerant for the faults
  on the registers is, after the grouping, a fault-tolerant table over the alphabet of registers.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4, 10.1.4, Definitions 10.1–10.5, 10.10, 10.11, 10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip BlockCode EnvSlice

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {V V' Mm Λ : Type}
  [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype Λ] [DecidableEq Λ]
  (f : V' ≃ V × Λ)

/-! ### The registers of a location -/

/-- **A configuration of the registers as a configuration of their systems.** -/
def regE : (V → Λ → Lb) ≃ (V' → Lb) where
  toFun x v := x (f v).1 (f v).2
  invFun y v j := y (f.symm (v, j))
  left_inv x := by simp
  right_inv y := by simp

section Shape

variable {n : ℕ} (e : Fin n ↪ V')

/-- The registers that contain one of the systems `e`. -/
def regSet : Finset V := univ.image fun i => (f (e i)).1

/-- The registers of the systems `e`, numbered. -/
noncomputable def regPos : Fin (#(regSet f e)) ↪ V :=
  (regSet f e).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- The systems `e` as systems of the numbered registers. -/
noncomputable def regEmb : {e' : Fin n ↪ Fin (#(regSet f e)) × Λ // ∀ b, ∃ i, (e' i).1 = b} := by
  refine ⟨⟨fun i => ((regSet f e).equivFin ⟨(f (e i)).1, mem_image_of_mem _ (mem_univ i)⟩,
    (f (e i)).2), fun i j h => ?_⟩, fun b => ?_⟩
  · have h1 := (Prod.ext_iff.1 h).1
    have h2 := (Prod.ext_iff.1 h).2
    have h3 := congrArg Subtype.val ((regSet f e).equivFin.injective h1)
    exact e.injective (f.injective (Prod.ext h3 h2))
  · obtain ⟨i, -, hi⟩ := mem_image.1 ((regSet f e).equivFin.symm b).property
    refine ⟨i, ?_⟩
    rw [← (regSet f e).equivFin.apply_symm_apply b]
    exact congrArg _ (Subtype.ext hi)

omit [Fintype V] [Fintype V'] [DecidableEq V'] [Fintype Λ] [DecidableEq Λ] in
/-- The register of a system. -/
theorem regPos_regEmb (i : Fin n) : regPos f e ((regEmb f e).val i).1 = (f (e i)).1 := by
  change (((regSet f e).equivFin.symm ((regSet f e).equivFin _) : regSet f e) : V) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype V] [Fintype V'] [DecidableEq V'] [Fintype Λ] [DecidableEq Λ] in
/-- The system of a register. -/
theorem snd_regEmb (i : Fin n) : ((regEmb f e).val i).2 = (f (e i)).2 := rfl

omit [Fintype Lb] in
/-- **An operator on some systems, placed through the registers.** -/
theorem lift_regPos (N : Matrix (Fin n → Lb) (Fin n → Lb) ℂ) :
    lift (regPos f e) ((lift (regEmb f e).val N).submatrix (Equiv.curry _ Λ Lb).symm
      (Equiv.curry _ Λ Lb).symm) = (lift e N).submatrix (regE f) (regE f) := by
  have hv : ∀ x : V → Λ → Lb, ((Equiv.curry (Fin (#(regSet f e))) Λ Lb).symm (x ∘ regPos f e)) ∘
      (regEmb f e).val = regE f x ∘ e := fun x => funext fun i => by
    change x (regPos f e ((regEmb f e).val i).1) ((regEmb f e).val i).2 = x _ _
    rw [regPos_regEmb, snd_regEmb]
  ext σ τ
  rw [lift_apply, submatrix_apply, submatrix_apply, lift_apply, lift_apply, hv, hv]
  have key : ((∀ b, (∀ a, regPos f e a ≠ b) → σ b = τ b) ∧ ∀ b, (∀ a, (regEmb f e).val a ≠ b) →
      (Equiv.curry _ Λ Lb).symm (σ ∘ regPos f e) b = (Equiv.curry _ Λ Lb).symm (τ ∘ regPos f e) b) ↔
      ∀ v, (∀ i, e i ≠ v) → regE f σ v = regE f τ v := by
    refine ⟨fun ⟨h1, h2⟩ v hw => ?_, fun h => ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
    · change σ (f v).1 (f v).2 = τ (f v).1 (f v).2
      by_cases hb : ∃ b, regPos f e b = (f v).1
      · obtain ⟨b, hb⟩ := hb
        have h3 := h2 (b, (f v).2) fun i hi => hw i (f.injective (Prod.ext
          (by rw [← hb, ← regPos_regEmb, hi])
          ((snd_regEmb f e i).symm.trans (congrArg Prod.snd hi))))
        change σ (regPos f e b) (f v).2 = τ (regPos f e b) (f v).2 at h3
        rwa [hb] at h3
      · exact congrFun (h1 _ fun b h => hb ⟨b, h⟩) _
    · funext j
      have h3 := h (f.symm (b, j)) fun i hi => hb ((regEmb f e).val i).1 (by
        rw [regPos_regEmb, hi, Equiv.apply_symm_apply])
      change σ (f (f.symm (b, j))).1 (f (f.symm (b, j))).2 = τ _ _ at h3
      simpa using h3
    · have h3 := h (f.symm (regPos f e b.1, b.2)) fun i hi => hb i (Prod.ext
        ((regPos f e).injective (by rw [regPos_regEmb, hi, Equiv.apply_symm_apply])) (by
          rw [snd_regEmb, hi, Equiv.apply_symm_apply]))
      change σ (f (f.symm (_, b.2))).1 (f (f.symm (_, b.2))).2 = τ _ _ at h3
      rw [Equiv.apply_symm_apply] at h3
      exact h3
  split_ifs with h1 h2 h3 h3 h3
  · rfl
  · exact absurd (key.1 ⟨h1, h2⟩) h3
  · exact absurd (key.2 h3).2 h2
  · rfl
  · exact absurd (key.2 h3).1 h1
  · rfl

omit [Fintype V] [DecidableEq V'] [Fintype Λ] [DecidableEq Λ] in
/-- **The systems of the registers of a location.** -/
theorem mem_map_regPos {v : V'} :
    (f v).1 ∈ univ.map (regPos f e) ↔ v ∈ spread (fun v => (f v).1) (univ.map e) := by
  rw [mem_spread]
  constructor
  · intro h
    obtain ⟨b, -, hb⟩ := mem_map.1 h
    obtain ⟨i, hi⟩ := (regEmb f e).property b
    exact ⟨e i, mem_map_of_mem _ (mem_univ _), by rw [← hb, ← hi, regPos_regEmb]⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨i, -, rfl⟩ := mem_map.1 hw
    rw [← h, ← regPos_regEmb]
    exact mem_map_of_mem _ (mem_univ _)

end Shape

omit [Fintype Lb] [DecidableEq Lb] [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  [Fintype Λ] [DecidableEq Λ] in
/-- **An operator on the registers `S` as an operator on their systems.** -/
theorem isSupportedOn_regE {S : Finset V} {S' : Finset V'} (h : ∀ v, v ∈ S' ↔ (f v).1 ∈ S)
    {N : Matrix (V → Λ → Lb) (V → Λ → Lb) ℂ}
    (hN : Matrix.IsSupportedOn (X := fun _ : V => Λ → Lb) N S) :
    Matrix.IsSupportedOn (X := fun _ : V' => Lb)
      (N.submatrix (regE f).symm (regE f).symm) S' := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => hN.1 _ _ ⟨(f v).1, fun h' => hv ((h v).2 h'), fun h' => hne ?_⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 => hN.2 _ _ _ _ (fun v hv => funext fun j => ?_)
      (fun v hv => funext fun j => ?_) (fun v hv => funext fun j => ?_)
      fun v hv => funext fun j => ?_⟩
  · have h1 : σ (f.symm (f v)) = τ (f.symm (f v)) := congrFun h' (f v).2
    rwa [f.symm_apply_apply] at h1
  · exact h1 _ ((h _).2 (by simpa using hv))
  · exact h2 _ ((h _).2 (by simpa using hv))
  · exact h3 _ fun h' => hv (by simpa using (h _).1 h')
  · exact h4 _ fun h' => hv (by simpa using (h _).1 h')

/-- A family of operators on the systems as operators on the registers. -/
def regG {I : Type} (g : I → Matrix (V' → Lb) (V' → Lb) ℂ) (o : I) :
    Matrix (V → Λ → Lb) (V → Λ → Lb) ℂ := (g o).submatrix (regE f) (regE f)

/-! ### Programs on registers -/

section Prog

variable [Nonempty Lb] {n : ℕ} (P : Prog A V' Mm n)

/-- **A program on systems grouped into registers** (Gottesman, Section 3.4, Definition 10.1): every
location acts on the registers that contain its systems. -/
noncomputable def Prog.regroup : Prog (A.reg Λ) V Mm n where
  sh i := ⟨P.sh i, #(regSet f (P.pos i)), regEmb f (P.pos i)⟩
  pos i := regPos f (P.pos i)
  sel i := P.sel i
  upd i := P.upd i

variable {f P} {Out Out' : Type} {ψ : (V → Λ → Lb) → ℂ} {hψ : star ψ ⬝ᵥ ψ = 1} {m0 : Mm}
  {read : Mm → (V → Λ → Lb) → Out} {ψ' : (V' → Lb) → ℂ} {hψ' : star ψ' ⬝ᵥ ψ' = 1} {m0' : Mm}
  {read' : Mm → (V' → Lb) → Out'} {R : Type} [Fintype R] [DecidableEq R]
  {F : Finset (Fin (n + 2))}

/-- **The gates of the program on the registers.** -/
theorem regG_gate (i : Fin (n + 2)) (m : Mm) :
    regG (I := A.O (P.sh i)) f ((P.cm ψ' hψ' m0' read').gate i m) =
      ((P.regroup f).cm ψ hψ m0 read).gate i m :=
  funext fun _ => (lift_regPos f (P.pos i) _).symm

variable (f R) in
/-- The relabelling of the systems and the environment. -/
abbrev regR : (V' → Lb) × R ≃ (V → Λ → Lb) × R := (regE f).symm.prodCongr (Equiv.refl R)

/-- **A realization of the program on the registers as a realization of the program on their
systems.** -/
noncomputable def ungroup (r : ((P.regroup f).cm ψ hψ m0 read).ViewRealization R F) :
    (P.cm ψ' hψ' m0' read').ViewRealization R F where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  I := r.I
  op i g k := (r.op i (regG f g) k).submatrix (regR f R) (regR f R)
  outc i g k := r.outc i (regG f g) k
  tp i m := by
    have h := (congrArg (fun g => ∑ k, (r.op i g k)ᴴ * r.op i g k) (regG_gate
      (ψ' := ψ') (hψ' := hψ') (m0' := m0') (read' := read') i m)).trans (r.tp i m)
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    refine Eq.trans ?_ ((congrArg (fun N => N.submatrix (regR f R) (regR f R)) h).trans
      (submatrix_one_equiv _))
    ext x y
    simp only [Matrix.sum_apply, submatrix_apply]
    rfl
  ideal i hi m := by
    obtain ⟨X, hX, hs⟩ := (congrArg (fun g => IdealCM (((P.regroup f).cm ψ hψ m0 read).gateK i m)
      ⟨r.I i, r.op i g⟩ (r.outc i g)) (regG_gate (ψ' := ψ') (hψ' := hψ') (m0' := m0')
        (read' := read') i m)).mpr (r.ideal i hi m)
    refine ⟨X, fun k => ?_, hs⟩
    refine (congrArg (fun N => N.submatrix (regR f R) (regR f R)) (hX k)).trans ?_
    ext x y
    change ((P.regroup f).cm ψ hψ m0 read).gate i m _ _ _ * _ =
      (P.cm ψ' hψ' m0' read').gate i m _ _ _ * _
    refine congrArg (· * _) ((congrFun (congrFun (lift_regPos f (P.pos i) _) _) _).trans ?_)
    simp only [submatrix_apply, regR, Equiv.prodCongr_apply, Prod.map_fst, Equiv.apply_symm_apply]
    rfl

variable (r : ((P.regroup f).cm ψ hψ m0 read).ViewRealization R F)

/-- The operator of a location. -/
theorem ungroup_op (i : Fin (n + 2)) (m : Mm) (k : r.I i) :
    (ungroup (ψ' := ψ') (hψ' := hψ') (m0' := m0') (read' := read') r).op i
      ((P.cm ψ' hψ' m0' read').gate i m) k =
      (r.op i (((P.regroup f).cm ψ hψ m0 read).gate i m) k).submatrix (regR f R) (regR f R) :=
  congrArg (fun g => (r.op i g k).submatrix (regR f R) (regR f R)) (regG_gate i m)

/-- The outcome of a location. -/
theorem ungroup_outc (i : Fin (n + 2)) (m : Mm) (k : r.I i) :
    (ungroup (ψ' := ψ') (hψ' := hψ') (m0' := m0') (read' := read') r).outc i
      ((P.cm ψ' hψ' m0' read').gate i m) k =
      r.outc i (((P.regroup f).cm ψ hψ m0 read).gate i m) k :=
  congrArg (fun g => r.outc i g k) (regG_gate i m)

/-- **The faults of the locations act on the systems of the registers.** -/
theorem ungroup_regLocal
    (hloc : ∀ i m k, RegLocal (r.op i (((P.regroup f).cm ψ hψ m0 read).gate i m) k)
      ((P.regroup f).blk i)) (i : Fin (n + 2)) (m : Mm) (k : r.I i) :
    RegLocal ((ungroup (ψ' := ψ') (hψ' := hψ') (m0' := m0') (read' := read') r).op i
      ((P.cm ψ' hψ' m0' read').gate i m) k) (spread (fun v => (f v).1) (P.blk i)) := by
  intro e e'
  rw [ungroup_op]
  exact isSupportedOn_regE f (fun v => (mem_map_regPos f (P.pos i)).symm) (hloc i m k e e')

/-- The outcomes along a path of the program on the registers as outcomes of the program on the
systems. -/
def ungroupO : ∀ l : List (Fin (n + 2)),
    ((P.regroup f).cm ψ hψ m0 read).OPath l → (P.cm ψ' hψ' m0' read').OPath l
  | [], _ => ()
  | _ :: l, o => (o.1, ungroupO l o.2)

/-- The memory along a path. -/
theorem ungroupO_runMem : ∀ (l : List (Fin (n + 2))) (m : Mm)
    (o : ((P.regroup f).cm ψ hψ m0 read).OPath l),
    (P.cm ψ' hψ' m0' read').runMem l m (ungroupO l o) =
      ((P.regroup f).cm ψ hψ m0 read).runMem l m o
  | [], _, _ => rfl
  | _ :: l, _, o => ungroupO_runMem l _ o.2

/-- The paths of a realization of the program on the registers as paths of the realization of the
program on the systems. -/
def ungroupP : ∀ l : List (Fin (n + 2)), r.PIdx l →
    (ungroup (ψ' := ψ') (hψ' := hψ') (m0' := m0') (read' := read') r).PIdx l
  | [], _ => ()
  | _ :: l, p => (p.1, ungroupP l p.2)

/-- The outcomes of a path. -/
theorem ungroup_pOut : ∀ (l : List (Fin (n + 2))) (m : Mm) (p : r.PIdx l),
    (ungroup (ψ' := ψ') (hψ' := hψ') (m0' := m0') (read' := read') r).pOut l m (ungroupP r l p) =
      ungroupO l (r.pOut l m p)
  | [], _, _ => rfl
  | x :: l, m, p => by
    refine Prod.ext (ungroup_outc r x m p.1) ?_
    change (ungroup r).pOut l (P.upd x m (A.vis _ ((ungroup r).outc x _ p.1)))
      (ungroupP r l p.2) = _
    rw [ungroup_outc]
    exact ungroup_pOut l _ p.2

/-- The operator of a path. -/
theorem ungroup_pOp : ∀ (l : List (Fin (n + 2))) (m : Mm) (p : r.PIdx l),
    (ungroup (ψ' := ψ') (hψ' := hψ') (m0' := m0') (read' := read') r).pOp l m (ungroupP r l p) =
      (r.pOp l m p).submatrix (regR f R) (regR f R)
  | [], _, _ => (submatrix_one_equiv _).symm
  | x :: l, m, p => by
    change (ungroup r).pOp l (P.upd x m (A.vis _ ((ungroup r).outc x _ p.1))) (ungroupP r l p.2) *
      (ungroup r).op x _ p.1 = _
    rw [ungroup_outc, ungroup_op]
    refine (congrArg (· * _) (ungroup_pOp l _ p.2)).trans ?_
    rw [submatrix_mul_equiv]
    rfl

end Prog

/-! ### Gadget tables on registers -/

section Table

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {W Vb Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Vb] [DecidableEq Vb] [Fintype Rb] [DecidableEq Rb]
  (K : Kit A' A Vb Sc Rb) (e : Vb ≃ W × Λ)

/-- The systems of several blocks grouped into registers. -/
def blkE (a : ℕ) : Fin a × Vb ≃ (Fin a × W) × Λ :=
  ((Equiv.refl _).prodCongr e).trans (Equiv.prodAssoc _ _ _).symm

/-- **A gadget table whose physical systems are grouped into registers** (Gottesman, Section 3.4,
Definition 10.5): the same code and the same programs, over the alphabet of registers. -/
noncomputable def regroup [Nonempty Lb] : Kit A' (A.reg Λ) W Sc Rb where
  code := K.code.reindexY (regE e)
  rdW x := K.rdW fun v => x (e v).1 (e v).2
  rdW_dec l s σ h := K.rdW_dec l s (regE e σ) h
  s0 := K.s0
  ne := K.ne
  ec := K.ec.regroup e
  ec_self := K.ec_self
  ng := K.ng
  gsh σ i := ⟨K.gsh σ i, _, regEmb (blkE e _) (K.gpos σ i)⟩
  gpos σ i := regPos (blkE e _) (K.gpos σ i)
  gsel := K.gsel
  gupd := K.gupd
  fin := K.fin
  gad_self := K.gad_self
  fin_indep := K.fin_indep
  glen := K.glen
  ng_le := K.ng_le
  amax := K.amax
  ar_le := K.ar_le

/-- The fragile locations of a table after the grouping. -/
theorem FragLocal.regroup [Nonempty Lb] {K : Kit A' A Vb Sc Rb} {fr' : A'.Sh → Bool}
    {fr : A.Sh → Bool} (h : K.FragLocal fr' fr) :
    (K.regroup e).FragLocal fr' fun σ => fr σ.1 :=
  ⟨h.ec, h.gad, h.one⟩

variable [Inhabited Lb] {C : Type} [DecidableEq C]

/-- **The gadget table is fault tolerant for a code correcting `t` errors when faults act on
registers** (Gottesman, Definitions 10.10, 10.11, 10.17, 10.18, with the fragile shapes `fr` of
Section 13.5): `p` gives the register of every system of a block, and a location acts on its
systems and on the other systems of their registers. In every realization, every slice of a Kraus
operator of the error correction satisfies the ECRP and the ECCP, and every slice of a Kraus
operator of a gadget satisfies the GPP and the GCP for the operator of an outcome that `fin` reads;
for a fragile shape this is asked without faults only. -/
structure IsFTFOn (p : Vb → C) (t : ℕ) (fr : A'.Sh → Bool) : Prop where
  ec : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ne + 2))}
    (r : K.ecC.ViewRealization R F),
    (∀ i m k, RegLocal (r.op i (K.ecC.gate i m) k) (spread p (K.ec.blk i))) →
    ∀ (u u' : R) (s : Sc) (pth : r.PIdx (List.finRange (K.ne + 2))),
      K.code.IsECb t (esl u u' (r.pOp (List.finRange (K.ne + 2)) s pth)) #F
  gad : ∀ (σ : A'.Sh) (q : A'.P σ) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (K.ng σ + 2))} (r : (K.gadC σ q).ViewRealization R F),
    (∀ i m k, RegLocal (r.op i ((K.gadC σ q).gate i m) k)
      (spread (Prod.map id p) ((K.gadAt σ q).blk i))) → (fr σ = true → #F = 0) →
    ∀ s : Fin (A'.ar σ) → Sc,
      ∃ lab : (K.gadC σ q).OPath (List.finRange (K.ng σ + 2)) → A'.O σ,
        (∀ o, A'.vis σ (lab o) = K.fin σ ((K.gadC σ q).runMem (List.finRange (K.ng σ + 2)) s o)) ∧
        ∀ ρ : Fin (A'.ar σ) → ℕ, ∑ c, ρ c + #F ≤ t →
          ∀ (u u' : R) (pth : r.PIdx (List.finRange (K.ng σ + 2))),
            ∃ Y, (K.code.gFilt univ fun _ => ∑ c, ρ c + #F) * Y = Y ∧
              K.code.gDec (Fin (A'.ar σ)) *
                (esl u u' (r.pOp (List.finRange (K.ng σ + 2)) s pth)).submatrix
                  (Equiv.curry (Fin (A'.ar σ)) Vb Lb).symm
                  (Equiv.curry (Fin (A'.ar σ)) Vb Lb).symm *
                (K.code.gDec (Fin (A'.ar σ)))ᴴ *
                  ((1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
                    K.code.gFilt univ ρ) =
              A'.gate σ q (lab (r.pOut (List.finRange (K.ng σ + 2)) s pth)) ⊗ₖ Y

variable {K} {t : ℕ} {fr : A'.Sh → Bool}

/-- **If every system is a register of its own, the table is fault tolerant** (Gottesman,
Definition 10.5). -/
theorem IsFTFOn.isFTF (h : K.IsFTFOn id t fr) : K.IsFTF t fr where
  ec r hloc e₀ s pth := K.code.isECb_envExt e₀ fun u u' =>
    h.ec r (fun i m k => by rw [spread_id]; exact hloc i m k) u u' s pth
  gad σ hσ q := by
    apply K.gadFTAt_of_slices σ q
    intro R _ _ F r hloc s ρ hρ
    obtain ⟨lab, h1, h2⟩ := h.gad σ q r (fun i m k => by
      rw [Prod.map_id, spread_id]; exact hloc i m k) (fun h' => absurd h' (by simp [hσ])) s
    exact ⟨lab, h1, h2 ρ hρ⟩
  gad0 σ _ q := by
    apply K.gadFT0_of_isGaMB σ q
    intro R _ _ r hloc s
    obtain ⟨lab, h1, h2⟩ := h.gad σ q r (fun i m k => by
      rw [Prod.map_id, spread_id]; exact hloc i m k) (fun _ => rfl) s
    simp only [card_empty] at h2
    refine ⟨lab, h1, fun u u' pth => ⟨Matrix.isSupportedOn_univ _, fun ρ hρ => ?_, fun ρ hρ => ?_⟩⟩
    · obtain ⟨Y, hY, hG⟩ := h2 ρ hρ u u' pth
      rw [Matrix.mul_assoc]
      exact (congrArg _ hG).trans ((KitMeas.one_kronecker_mul_of_eq hY _).trans hG.symm)
    · obtain ⟨Y, -, hG⟩ := h2 ρ hρ u u' pth
      exact ⟨Y, hG⟩

variable {e}

/-- **A table that is fault tolerant for faults on the registers is, after the grouping, fault
tolerant** over the alphabet of registers (Gottesman, Definition 10.5). -/
theorem IsFTFOn.regroup (h : K.IsFTFOn (fun v => (e v).1) t fr) :
    (K.regroup e).IsFTFOn id t fr where
  ec {R} _ _ {F} r hloc u u' s pth := by
    let r' : K.ecC.ViewRealization R F := ungroup (P := K.ec) (f := e) r
    have h1 := h.ec r' (ungroup_regLocal (P := K.ec) (f := e) r fun i m k => by
      have h2 := hloc i m k
      rwa [spread_id] at h2) u u' s (ungroupP (P := K.ec) (f := e) r _ pth)
    have h3 : r'.pOp (List.finRange (K.ne + 2)) s (ungroupP (P := K.ec) (f := e) r _ pth) =
        (r.pOp (List.finRange (K.ne + 2)) s pth).submatrix (regR e R) (regR e R) :=
      ungroup_pOp (P := K.ec) (f := e) r _ s pth
    rw [h3] at h1
    exact IsECb.of_relabel (regE e) (Equiv.refl _) (Equiv.refl _) rfl (fun _ => rfl) h1
  gad σ q {R} _ _ {F} r hloc hF s := by
    let r' : (K.gadC σ q).ViewRealization R F := ungroup (P := K.gadAt σ q) (f := blkE e _) r
    have hsp : ∀ S : Finset (Fin (A'.ar σ) × Vb), spread (fun v => (blkE e _ v).1) S =
        spread (Prod.map id fun v => (e v).1) S := fun S => rfl
    obtain ⟨lab, h1, h2⟩ := h.gad σ q r' (fun i m k => by
      rw [← hsp]
      refine ungroup_regLocal (P := K.gadAt σ q) (f := blkE e _) r (fun i m k => ?_) i m k
      have h2 := hloc i m k
      rwa [Prod.map_id, spread_id] at h2) hF s
    refine ⟨fun o => lab (ungroupO (P := K.gadAt σ q) (f := blkE e _) _ o), fun o => ?_,
      fun ρ hρ u u' pth => ?_⟩
    · exact (h1 _).trans
        (congrArg (K.fin σ) (ungroupO_runMem (P := K.gadAt σ q) (f := blkE e _) _ _ _))
    · obtain ⟨Y, hY, hG⟩ := h2 ρ hρ u u' (ungroupP (P := K.gadAt σ q) (f := blkE e _) r _ pth)
      refine ⟨Y, hY, ?_⟩
      have h3 : r'.pOp (List.finRange (K.ng σ + 2)) s
          (ungroupP (P := K.gadAt σ q) (f := blkE e _) r _ pth) =
            (r.pOp (List.finRange (K.ng σ + 2)) s pth).submatrix (regR (blkE e _) R)
              (regR (blkE e _) R) := ungroup_pOp (P := K.gadAt σ q) (f := blkE e _) r _ s pth
      have h4 : r'.pOut (List.finRange (K.ng σ + 2)) s
          (ungroupP (P := K.gadAt σ q) (f := blkE e _) r _ pth) =
            ungroupO (P := K.gadAt σ q) (f := blkE e _) _
              (r.pOut (List.finRange (K.ng σ + 2)) s pth) :=
        ungroup_pOut (P := K.gadAt σ q) (f := blkE e _) r _ s pth
      rw [h3, h4] at hG
      refine Eq.trans ?_ hG
      refine congrArg (· * _) ((reindexY_gDec_conj K.code (regE e) _).trans ?_)
      rfl

/-- **The grouped table is fault tolerant** (Gottesman, Definition 10.5). -/
theorem IsFTFOn.isFTF_regroup (h : K.IsFTFOn (fun v => (e v).1) t fr) :
    (K.regroup e).IsFTF t fr := h.regroup.isFTF

end Table

end Kit

end HilbertMB
