/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.MagicCompact
/-!
# One level of the `[[25, 1, 5]]` tower on a single line with injected magic states

Gottesman, Section 15.2.2 (p. 284) with Section 13.4. The level of the universal tower with
magic states injected by noisy encoders (`BS5Inj.JLevel.next`) is put on a single line: the
compact injected circuit (`BS5Line.injCc`) is placed block by block (`BS5Line.e26`) and every
`CNOT`, of the encoders as well as of the gadgets, is routed by SWAP gates along the line
(`CSSLine.lineConv`). A fault of a SWAP location of an encoder is charged to its encoder, a
fault of a SWAP location of a gadget to its cell, as in `BS5Line.attOK`.

## Main definitions

* `BS5Line.okJ`: two locations of the injected circuit lie in the same encoder or cell.
* `BS5Line.lineRJ`: one level on the line with injection; `BS5Line.badJ`: its bad locations;
  `BS5Line.regJ`, `BS5Line.wlJ`: its register (the input sites) and their first locations.
* `BS5Inj.JLevel.lnext`: the next level of the tower with injection, on the line.

## Main statements

* `BS5Line.attOKJ`: every walk of the conversion can be charged within its encoder or cell.
* `BS5Line.bornLawI_conv`: the conversion along safe walks, in the Born rule, on every input.
* `BS5Line.bornLawI_lineJ` (**Lemma 14.5 and Theorem 14.6 for the line level with noisy
  encoders**).
* `BS5Line.injOK_lineRJ`, `BS5Inj.JGood.lnext`: injection and the invariants propagate.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 13.4, Lemma 14.5, Theorem 14.6.
-/

open Finset Matrix BS5Tower BS5Inj CSSLine
open CSSTower (Circuit Op Fault)
open CSSInput (bornLawI)

set_option synthInstance.maxSize 1024

namespace BS5Line

/-! ### The conversion in the Born rule -/

section Conv

variable {Out : Type} [DecidableEq Out]

open CSSInput CSSTower in
/-- **The conversion along safe walks, in the Born rule, on every input**: for Pauli faults `F`
of the converted circuit confined to `Φ` there are Pauli faults `G` of `D` confined to the
parents of `Φ` such that the converted circuit has, on every input, the Born law of `D`. -/
theorem bornLawI_conv (D : Circuit Out) {path : D.Q → D.Q → List D.Q} {ok : D.L → D.L → Prop}
    (hpath : PathOK path D.prog) (hatt : AttOK path D.prog ok) {Φ : Finset (conv D path).L}
    {F : (conv D path).L → Fault} (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : D.L → Fault, (∀ l, l ∉ Φ.biUnion (fun y => parents D.prog ok y.val) → G l = 0) ∧
      ∀ ρ, bornLawI (conv D path) ρ F = bornLawI D ρ G := by
  obtain ⟨G, hG, hsim⟩ := conv_simE D hpath hatt hF
  refine ⟨G, hG, fun ρ => funext fun out => ?_⟩
  refine (bornLawI_eq_wtr _ _ _ _).trans (Eq.trans ?_ (bornLawI_eq_wtr D ρ G out).symm)
  congr 1
  have hpt : ∀ x z : D.Q → Bool,
      wtr (conv D path) F (fun r => if (conv D path).readout r = out then 1 else 0)
        (ppoB x z) = wtr D G (fun r => if D.readout r = out then 1 else 0) (ppoB x z) := by
    intro x z
    refine (wtr_ppoB (conv D path) F _ x z).trans (Eq.trans ?_ (wtr_ppoB D G _ x z).symm)
    refine (lawOf_eq_avg (fun ω => (conv D path).readout (grecord (conv D path) x z F ω))
      out).symm.trans (Eq.trans ?_ (lawOf_eq_avg (fun τ => D.readout (grecord D x z G τ)) out))
    refine congrArg Complex.ofReal ?_
    have e : (fun ω => (conv D path).readout (grecord (conv D path) x z F ω)) =
        fun ω => D.readout (grecord D x z G (tapeHom D path ω + 0)) :=
      funext fun ω => by rw [add_zero]; exact hsim x z ω
    rw [e]
    exact congrFun (lawOf_comp_add (tapeHom D path) (tapeHom_surjective D path) 0
      fun τ => D.readout (grecord D x z G τ)) out
  have hρ := sum_ppCoef_smul ρ
  refine (congrArg (wtr (conv D path) F _) hρ.symm).trans
    (Eq.trans ?_ (congrArg (wtr D G (fun r => if D.readout r = out then 1 else 0)) hρ))
  refine (wtr_finsum _ _ _ _ _).trans (Eq.trans ?_ (wtr_finsum _ _ _ _ _).symm)
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (wtr_sum _ _ _ _ _ _).trans (Eq.trans ?_ (wtr_sum _ _ _ _ _ _).symm)
  exact Finset.sum_congr rfl fun z _ => congrArg (ppCoef ρ x z * ·) (hpt x z)

end Conv

/-! ### Charging walks under a prefix and a relabelling -/

section Relab

variable {Q L L' : Type} [DecidableEq Q]

/-- **Relabelling the locations keeps an error erased.** -/
theorem kills_relab (f : L → L') (w : Q) :
    ∀ P : List (L × Op Q), Kills w (P.map fun x => (f x.1, x.2)) ↔ Kills w P
  | [] => Iff.rfl
  | y :: P => by
    simp only [List.map_cons, Kills]
    split_ifs
    · exact Iff.rfl
    · exact kills_relab f w P

/-- **A walk charged in a program stays charged after a prefix and a relabelling of the
locations**, when the relabelling carries the charging relation `ok` into `ok'`. -/
theorem attOK_relab (f : L → L') (E : List (L' × Op Q)) {path : Q → Q → List Q}
    {P : List (L × Op Q)} {ok : L → L → Prop} {ok' : L' → L' → Prop}
    (hok : ∀ l l', ok l l' → ok' (f l) (f l')) (hatt : AttOK path P ok) {x : L × Op Q}
    (hx : x ∈ P) {a b : Q} {h : a ≠ b} (hc : x.2 = .cnot a b h) {w : Q} (hw : w ∈ path a b) :
    (∃ y ∈ E ++ P.map (fun x => (f x.1, x.2)), ok' (f x.1) y.1 ∧
      (AdjA (E ++ P.map (fun x => (f x.1, x.2))) (f x.1) y w ∨
        AdjB (E ++ P.map (fun x => (f x.1, x.2))) (f x.1) y w)) ∨
      Erased (E ++ P.map (fun x => (f x.1, x.2))) (f x.1) w := by
  set g : L × Op Q → L' × Op Q := fun x => (f x.1, x.2)
  rcases hatt x hx a b h hc w hw with ⟨y, hy, hxy, hadj⟩ | ⟨pre, z, post, hz, hP, hk⟩
  · refine Or.inl ⟨g y, List.mem_append_right _ (List.mem_map_of_mem hy), hok _ _ hxy, ?_⟩
    rcases hadj with ⟨pre, z, mid, post, hz, hP, hwy, hmid⟩ |
      ⟨pre, z, mid, post, hz, hP, hwy, hmid⟩
    · refine Or.inl ⟨E ++ pre.map g, g z, mid.map g, post.map g, congrArg f hz,
        by rw [hP]; simp, hwy, fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      exact hmid u' hu'
    · refine Or.inr ⟨E ++ pre.map g, g z, mid.map g, post.map g, congrArg f hz,
        by rw [hP]; simp, hwy, fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      exact hmid u' hu'
  · exact Or.inr ⟨E ++ pre.map g, g z, post.map g, congrArg f hz, by rw [hP]; simp,
      (kills_relab f w post).mpr hk⟩

end Relab

/-! ### The locations of a converted program -/

section RawSupp

variable {Q L : Type} [DecidableEq Q]

/-- **The qubits of a location of the converted program**: those of its location of the
program, or a site of the walk of its `CNOT`. -/
theorem exists_of_mem_supp_rawProg {path : Q → Q → List Q} {P : List (L × Op Q)}
    {y : RL L Q × Op Q} (hy : y ∈ rawProg path P) {w : Q} (hw : w ∈ y.2.supp) :
    ∃ x ∈ P, w ∈ x.2.supp ∨ ∃ a b h, x.2 = .cnot a b h ∧ w ∈ path a b := by
  obtain ⟨x, hx, hy⟩ := mem_rawProg hy
  refine ⟨x, hx, ?_⟩
  have hb := (mem_labB hy).2.1
  obtain ⟨l, op⟩ := x
  cases op with
  | cnot a b h =>
    have hw' := mem_supp_routed hb w hw
    simp only [List.mem_cons] at hw'
    rcases hw' with rfl | rfl | hw'
    · exact Or.inl (by simp [Op.supp])
    · exact Or.inl (by simp [Op.supp])
    · exact Or.inr ⟨a, b, h, rfl, hw'⟩
  | _ q =>
    simp only [blockOf, List.mem_singleton, Prod.mk.injEq] at hb
    exact Or.inl (hb.1 ▸ hw)

variable {Out : Type}

/-- **A decomposition of the converted program at a location**, read on the converted
circuit: the locations before it, the location itself and the locations after it. -/
theorem exists_conv_prog_eq (D : Circuit Out) (path : D.Q → D.Q → List D.Q)
    {A B : List (RL D.L D.Q × Op D.Q)} {y : RL D.L D.Q × Op D.Q}
    (h : rawProg path D.prog = A ++ y :: B) :
    ∃ A' y' B', (conv D path).prog = A' ++ y' :: B' ∧ (∀ z ∈ A', (z.1.val, z.2) ∈ A) ∧
      y'.1.val = y.1 ∧ y'.2 = y.2 := by
  have hm : (conv D path).prog.map (fun z => (z.1.val, z.2)) = rawProg path D.prog := by
    simp [conv, List.map_pmap, List.pmap_eq_map]
  rw [h] at hm
  obtain ⟨l₁, l₂, hl, h1, h2⟩ := List.map_eq_append_iff.mp hm
  obtain ⟨y', l₂', rfl, hy, -⟩ := List.map_eq_cons_iff.mp h2
  exact ⟨l₁, y', l₂', hl, fun z hz => h1 ▸ List.mem_map_of_mem hz, congrArg Prod.fst hy,
    congrArg Prod.snd hy⟩

end RawSupp

/-! ### Sites acted on before a later block of the compact `FT(C)` -/

section Before

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **Every site of a block is acted on before a later location on the block**: if the
location `x₁` acts on `q` and the later location `x₀` acts on `q` again, every site of the
block of `q` is acted on before the gadget of `x₀` and before the EC gadgets of its links. -/
theorem exists_before_of_first (hP : (P.map Prod.fst).Nodup) {Pre Mid : List (L × Op Q)}
    {x₁ x₀ : L × Op Q} (h : P = Pre ++ x₁ :: Mid) {q : Q} (hq₁ : q ∈ x₁.2.supp)
    (hx₀ : x₀ ∈ Mid) (hq₀ : q ∈ x₀.2.supp) {x : Site P × Op (Q × Fin 26)}
    (hx : x ∈ (BS5Tower.gadProg P x₀.1 x₀.2).map (gC P) ++
      (BS5Tower.ecsOf P x₀.1 x₀.2.supp).map (gC P))
    {A B : List (Site P × Op (Q × Fin 26))}
    (hD : (BS5Tower.ftProg P).map (gC P) = A ++ x :: B) (i : Fin 26) :
    ∃ y ∈ A, ((q, i) : Q × Fin 26) ∈ y.2.supp := by
  have key : ∀ y ∈ (BS5Tower.gadProg P x₁.1 x₁.2).map (gC P) ++
      (BS5Tower.ecsOf P x₁.1 x₁.2.supp).map (gC P), y ∈ A :=
    fun y hy => mem_of_before_block hP h hx₀ hy hx hD
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · obtain ⟨y, hy, hys⟩ :=
      exists_mem_ecProg_anc (⟨(x₁.1, q), isLink_of_mem hP h hq₁ hx₀ hq₀⟩ : CSSTower.Lnk P)
    refine ⟨y, key y (List.mem_append_right _ ?_), hys⟩
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (mem_ecsOf_of_mem_ecProg rfl hq₁ hy')
  · have hj : idx (idx.symm j) = j := idx.apply_symm_apply j
    refine ⟨gC P (gs P x₁.1 (idx.symm j), BS5Tower.gadOp P x₁.2 (idx.symm j)),
      key _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_map.mpr ⟨_, mem_posList _, rfl⟩))), ?_⟩
    have := mem_supp_gC_gad (P := P) hq₁ x₁.1 (idx.symm j)
    rwa [hj] at this

end Before

/-! ### The line level with injection -/

section Level

variable {Out : Type} {N : ℕ}

/-- Two locations of the injected circuit lie **in the same encoder or in the same cell**: both
in the encoder of one register qubit, or both sites of one cell of `FT(C)`. -/
def okJ (C : Circuit Out) (R : Finset C.Q) (x y : IL C R) : Prop :=
  Sum.elim (fun a => Sum.elim (fun b => a.1 = b.1) (fun _ => False) y)
    (fun s => Sum.elim (fun _ => False) (fun s' => SameCell s s') y) x

/-- **One level on the line with injection**: the compact injected circuit placed on the line
by `e26 e` and converted by SWAP gates, as a reducible definition. -/
noncomputable abbrev lineRJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) :
    Circuit Out where
  Q := C.Q × Fin 26
  L := Lab (injCc C R) (LineBitTower.linePath (e26 e))
  prog := (lineConv (injCc C R) (e26 e)).prog
  nodup := (lineConv (injCc C R) (e26 e)).nodup
  complete := (lineConv (injCc C R) (e26 e)).complete
  basis := (lineConv (injCc C R) (e26 e)).basis
  readout := (lineConv (injCc C R) (e26 e)).readout

/-- The parents of the faults of the line circuit with injection. -/
noncomputable abbrev lparJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N)
    (Φ : Finset (lineRJ C R e).L) : Finset (IL C R) :=
  Φ.biUnion fun y => parents (injCc C R).prog (okJ C R) y.val

/-- **The bad locations of a fault path of the line level with injection** (Definition 15.1):
the locations of `C` whose extended rectangle has three faulty parents, and the first wait of
every register qubit whose encoder has a faulty location. -/
noncomputable def badJ (C : Circuit Out) (R : Finset C.Q) (wl : C.Q → C.L) (e : C.Q ≃ Fin N)
    (Φ : Finset (lineRJ C R e).L) : Finset C.L :=
  badS C.nodup (phiS C R wl (lparJ C R e Φ))

/-- **The register of the line level**: the input sites of the blocks of the register. -/
noncomputable def regJ (C : Circuit Out) (R : Finset C.Q) : Finset (C.Q × Fin 26) :=
  R.image fun r => (r, inS)

/-- **The first locations of the line level**: on the input site of the block of a register
qubit, the input wait of its encoder (an arbitrary location on the other sites). -/
noncomputable def wlJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) (wl : C.Q → C.L)
    (b : C.Q × Fin 26) : (lineRJ C R e).L :=
  main (injCc C R) (LineBitTower.linePath (e26 e))
    (if h : b.1 ∈ R then .inl (⟨b.1, h⟩, .inl (0, 0)) else .inr (gs C.prog (wl b.1) (0, 0)))

theorem wlJ_inS (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) (wl : C.Q → C.L) {r : C.Q}
    (hr : r ∈ R) : wlJ C R e wl (r, inS) =
      main (injCc C R) (LineBitTower.linePath (e26 e)) (.inl (⟨r, hr⟩, .inl (0, 0))) := by
  simp [wlJ, hr]

/-- **Every `CNOT` of the line level with injection acts on neighbours of the line.** -/
theorem lineNN_lineRJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) :
    LineNN (e26 e) (lineRJ C R e).prog :=
  isNN_lineConv (injCc C R) (e26 e)

/-- **A qubit of a `CNOT` of `C` is acted on by an earlier location**, when every register
qubit starts with a wait and every other qubit is prepared first. -/
theorem exists_first_of_injOK {C : Circuit Out} {R : Finset C.Q} {wl : C.Q → C.L}
    (hok : InjOK C R wl) {x₀ : C.L × Op C.Q} (hx₀ : x₀ ∈ C.prog) {a b : C.Q} {h : a ≠ b}
    (hc : x₀.2 = .cnot a b h) {q : C.Q} (hq : q ∈ x₀.2.supp) :
    ∃ Pre x₁ Mid, C.prog = Pre ++ x₁ :: Mid ∧ q ∈ x₁.2.supp ∧ x₀ ∈ Mid := by
  by_cases hr : q ∈ R
  · obtain ⟨pre, post, hP, hpre⟩ := hok.wait q hr
    refine ⟨pre, (wl q, .wait q), post, hP, by simp [Op.supp], ?_⟩
    rw [hP] at hx₀
    rcases List.mem_append.mp hx₀ with h' | h'
    · exact absurd hq (hpre x₀ h')
    · rcases List.mem_cons.mp h' with rfl | h'
      · simp at hc
      · exact h'
  · exact exists_first_of_firstPrep (hok.fresh q hr) hx₀ hq (by rw [hc]; simp)

/-- **The walk of a `CNOT` of the compact `FT(C)` crosses only sites acted on earlier**, when
every qubit of a `CNOT` of `C` is acted on by an earlier location of `C` and the `CNOT`s of `C`
act on neighbours of the line. -/
theorem exists_before_walk_ft (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (hfirst : ∀ x₀ ∈ C.prog, ∀ a₀ b₀ h₀, x₀.2 = .cnot a₀ b₀ h₀ → ∀ q ∈ x₀.2.supp,
      ∃ Pre x₁ Mid, C.prog = Pre ++ x₁ :: Mid ∧ q ∈ x₁.2.supp ∧ x₀ ∈ Mid)
    {A B : List (Site C.prog × Op (C.Q × Fin 26))} {x : Site C.prog × Op (C.Q × Fin 26)}
    (hD : (BS5Tower.ftProg C.prog).map (gC C.prog) = A ++ x :: B) {a b : C.Q × Fin 26}
    {h : a ≠ b} (hx : x.2 = .cnot a b h) {s : C.Q × Fin 26}
    (hs : s ∈ LineBitTower.linePath (e26 e) a b) : ∃ y ∈ A, s ∈ y.2.supp := by
  obtain ⟨q, i⟩ := s
  have hxm : x ∈ (BS5Tower.ftProg C.prog).map (gC C.prog) := by
    rw [hD]
    exact List.mem_append_right _ List.mem_cons_self
  have hi := i.isLt
  rcases cnot_cases hxm hx with ⟨x₀, hx₀, a₀, b₀, hab, p, hop, rfl, rfl, rfl⟩ |
    ⟨x₀, hx₀, k, hk1, hk2, y, hy, pp, rfl, rfl, rfl⟩ <;>
  have hm := LineBitTower.mem_linePath (e := e26 e) h hs <;>
  rw [val_e26, val_e26, val_e26] at hm
  · have hadj := hNN x₀ hx₀ a₀ b₀ hab hop
    unfold Geometry.LineAdj at hadj
    simp only [Fin.val_succ] at hm
    have hp := (idx p).isLt
    have hq : q ∈ x₀.2.supp := by
      have : (e q : ℕ) = e a₀ ∨ (e q : ℕ) = e b₀ := by omega
      rw [hop]
      rcases this with h' | h' <;> simp [Op.supp, e.injective (Fin.ext h')]
    obtain ⟨Pre, x₁, Mid, hP, hq₁, hx₀'⟩ := hfirst x₀ hx₀ a₀ b₀ hab hop q hq
    exact exists_before_of_first C.nodup hP hq₁ hx₀' hq
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map.mpr ⟨p, mem_posList p, rfl⟩)))
      hD i
  · simp only [Fin.val_succ, Fin.val_zero] at hm
    have hpp := (idx pp).isLt
    have hq : q = k.val.2 := fst_eq_of_between e (w := (q, i)) (i := (idx pp) + 1) (j := 0)
      (by simpa using hm.1) (by simpa using hm.2) (by omega) (by omega)
    subst hq
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hm
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    refine exists_gad_before_ecs C.nodup hx₀ hk2 ?_ hD j
    exact List.mem_map_of_mem (mem_ecsOf_of_mem_ecProg hk1 hk2 (List.mem_map_of_mem hy))

/-- An encoder location of the injected circuit, on the compact blocks. -/
abbrev encC (C : Circuit Out) (R : Finset C.Q) (x : (RQ C R × EL) × Op (BQ C.prog)) :
    IL C R × Op (C.Q × Fin 26) :=
  (.inl x.1, cmap (σB C.prog) x.2)

/-- **The first stage of the encoder** of the register qubit `r`, on its compact block. -/
noncomputable def encS1 (C : Circuit Out) (R : Finset C.Q) (r : RQ C R) :
    List (IL C R × Op (C.Q × Fin 26)) :=
  posList.map fun p => encC C R ((r, .inl p), (st1 p).map (blk C r.val) (blk_inj C r.val))

/-- **The second stage of the encoder** of the register qubit `r`, on its compact block. -/
noncomputable def encS2 (C : Circuit Out) (R : Finset C.Q) (r : RQ C R) :
    List (IL C R × Op (C.Q × Fin 26)) :=
  posT.map fun p => encC C R ((r, .inr p), (st2 p).map (blk C r.val) (blk_inj C r.val))

/-- The encoder of a register qubit on its compact block: its two stages. -/
theorem map_encR (C : Circuit Out) (R : Finset C.Q) (r : RQ C R) :
    (encR C R r).map (encC C R) = encS1 C R r ++ encS2 C R r := by
  simp [encR, encL, encS1, encS2, List.map_map, Function.comp_def]

/-- **The program of the compact injected circuit**: the encoders, then the compact `FT(C)`. -/
theorem injCc_prog (C : Circuit Out) (R : Finset C.Q) : (injCc C R).prog =
    (encAll C R).map (encC C R) ++
      ((BS5Tower.ftProg C.prog).map (gC C.prog)).map fun x => ((.inr x.1 : IL C R), x.2) := by
  simp [injCc, injProg, List.map_map, Function.comp_def]

/-- **The program of the compact injected circuit around the encoder of `r`.** -/
theorem injCc_prog_eq (C : Circuit Out) (R : Finset C.Q) {r : RQ C R} {L1 L2 : List (RQ C R)}
    (hL : R.attach.toList = L1 ++ r :: L2) : (injCc C R).prog =
      (L1.flatMap (encR C R)).map (encC C R) ++ (encS1 C R r ++ encS2 C R r) ++
        ((L2.flatMap (encR C R)).map (encC C R) ++
          ((BS5Tower.ftProg C.prog).map (gC C.prog)).map fun x => ((.inr x.1 : IL C R), x.2)) := by
  rw [injCc_prog, encAll, hL, List.flatMap_append, List.flatMap_cons, List.map_append,
    List.map_append, map_encR]
  simp only [List.append_assoc]
  rfl

/-- The qubits of an encoder location: data sites of the block of its register qubit. -/
theorem supp_encR (C : Circuit Out) (R : Finset C.Q) {r : RQ C R}
    {y : IL C R × Op (C.Q × Fin 26)} (hy : y ∈ (encR C R r).map (encC C R))
    {s : C.Q × Fin 26} (hs : s ∈ y.2.supp) : ∃ u : Pos, s = (r.val, (idx u).succ) := by
  obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
  obtain ⟨q, hq, rfl⟩ := supp_cmap_subset (σB C.prog) hs
  obtain ⟨p, rfl⟩ := encR_supp C R r y' hy' q hq
  exact ⟨p, rfl⟩

/-- **The first stage of an encoder acts on every data site of its block.** -/
theorem exists_encS1 (C : Circuit Out) (R : Finset C.Q) (r : RQ C R) (p : Pos) :
    ∃ y ∈ encS1 C R r, ((r.val, (idx p).succ) : C.Q × Fin 26) ∈ y.2.supp := by
  refine ⟨_, List.mem_map.mpr ⟨p, mem_posList p, rfl⟩, ?_⟩
  refine mem_supp_cmap (σB C.prog) (mem_supp_map (hι := blk_inj C r.val) ?_)
  unfold st1
  split_ifs <;> simp [Op.supp]

/-- The first stage of an encoder has no `CNOT`. -/
theorem ne_cnot_of_mem_encS1 (C : Circuit Out) (R : Finset C.Q) {r : RQ C R}
    {y : IL C R × Op (C.Q × Fin 26)} (hy : y ∈ encS1 C R r) {a b : C.Q × Fin 26}
    (h : a ≠ b) : y.2 ≠ .cnot a b h := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
  unfold st1
  split_ifs <;> simp [Op.map, cmap]

/-- **The walk of an encoder `CNOT` on the line** passes only data sites of the block of its
register qubit. -/
theorem walk_encR (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) {r : RQ C R}
    {x : IL C R × Op (C.Q × Fin 26)} (hx : x ∈ (encR C R r).map (encC C R))
    {a b : C.Q × Fin 26} {h : a ≠ b} (hc : x.2 = .cnot a b h) {w : C.Q × Fin 26}
    (hw : w ∈ LineBitTower.linePath (e26 e) a b) : ∃ p : Pos, w = (r.val, (idx p).succ) := by
  obtain ⟨u, rfl⟩ := supp_encR C R hx (s := a) (by rw [hc]; simp [Op.supp])
  obtain ⟨v, rfl⟩ := supp_encR C R hx (s := b) (by rw [hc]; simp [Op.supp])
  have hm := LineBitTower.mem_linePath (e := e26 e) h hw
  rw [val_e26, val_e26, val_e26] at hm
  simp only [Fin.val_succ] at hm
  have hu := (idx u).isLt
  have hv := (idx v).isLt
  have hw1 : w.1 = r.val := fst_eq_of_between e (i := idx u + 1) (j := idx v + 1)
    hm.1 hm.2 (by omega) (by omega)
  have hw0 : w.2 ≠ 0 := by
    intro h0
    have := hm.1
    rw [hw1, h0] at this
    simp at this
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hw0
  exact ⟨idx.symm j, Prod.ext hw1 (by simp [hj])⟩

/-- **Every walk of the line level with injection can be charged within its encoder or cell**:
the walk of a `CNOT` of an encoder passes data sites of its block, last used by the same
encoder; the walks of the gadgets are charged as in `BS5Line.attOK`. -/
theorem attOKJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog) :
    AttOK (LineBitTower.linePath (e26 e)) (injCc C R).prog (okJ C R) := by
  intro x hx a b h hc w hw
  rcases List.mem_append.mp (injCc_prog C R ▸ hx) with hx | hx
  · obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r, hr, hx₂⟩ := List.mem_flatMap.mp hx₂
    have hxS := List.mem_map_of_mem (f := encC C R) hx₂
    obtain ⟨p, rfl⟩ := walk_encR C R e hxS hc hw
    obtain ⟨y, hy, hwy⟩ := exists_encS1 C R r p
    rw [map_encR] at hxS
    have hne : y ≠ encC C R x₂ := fun he =>
      ne_cnot_of_mem_encS1 C R hy h ((congrArg Prod.snd he).trans hc)
    obtain ⟨L1, L2, hL⟩ := List.append_of_mem hr
    obtain ⟨y', hy'S, hadj⟩ := exists_adj_of_seg (injCc_prog_eq C R hL) hxS
      (List.mem_append_left _ hy) hne hwy
    refine Or.inl ⟨y', ?_, ?_, hadj⟩
    · rw [injCc_prog_eq C R hL]
      exact List.mem_append_left _ (List.mem_append_right _ hy'S)
    · obtain ⟨x₃, -, rfl⟩ := List.mem_map.mp hx₂
      rcases List.mem_append.mp hy'S with h' | h' <;> obtain ⟨_, -, rfl⟩ := List.mem_map.mp h' <;>
        rfl
  · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    rw [injCc_prog]
    exact attOK_relab Sum.inr _ (fun _ _ h => h) (attOK e hNN) hx' hc hw

/-- **Lemma 14.5 and Theorem 14.6 for the line level with noisy encoders, on every input, in
the Born rule**: for Pauli faults `F` of the line circuit with injection confined to `Φ` there
are Pauli faults `G` of `C` confined to the bad locations `badJ Φ` such that, for every input
`ρ`, the line circuit on the physical input `liftMc ρ` (the raw states at the input sites, `|0⟩`
elsewhere) has the Born law of `C` on `ρ`. -/
theorem bornLawI_lineJ [DecidableEq Out] (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L}
    (hok : InjOK C R wl) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    {Φ : Finset (lineRJ C R e).L} {F : (lineRJ C R e).L → Fault} (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badJ C R wl e Φ → G l = 0) ∧
      ∀ ρ, bornLawI (lineRJ C R e) (liftMc ρ) F = bornLawI C ρ G := by
  obtain ⟨G1, hG1, hconv⟩ := bornLawI_conv (injCc C R) (pathOK_linePath (e26 e) _)
    (attOKJ C R e hNN) (Φ := Φ) hF
  obtain ⟨G, hG, hinj⟩ := bornLawI_injCc C R hok (Φ := lparJ C R e Φ) (F := G1) hG1
  exact ⟨G, hG, fun ρ => (hconv (liftMc ρ)).trans (hinj ρ)⟩

/-- **The line level with noisy encoders on a circuit with new bases and readout**, its bad
locations stated for the circuit itself (they do not depend on the bases). -/
theorem bornLawI_lineJ_reb {O : Type} [DecidableEq O] (C : Circuit Out) (R : Finset C.Q)
    {wl : C.Q → C.L} (hok : InjOK C R wl) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (b : C.L → Bool) (ro : (C.L → Bool) → O) {Φ : Finset (lineRJ C R e).L}
    {F : (lineRJ C R e).L → Fault} (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badJ C R wl e Φ → G l = 0) ∧
      ∀ ρ, bornLawI (lineRJ (reb C b ro) R e) (liftMc ρ) F = bornLawI (reb C b ro) ρ G :=
  bornLawI_lineJ (reb C b ro) R ⟨hok.wait, hok.fresh⟩ e hNN hF

/-- **Injection propagates on the line**: in the line circuit with injection, the first
location on the input site of every register block is the input wait of its encoder, and every
other site is prepared at its first location: the data sites of a register block by its
encoder, the blocks of the fresh qubits by their transversal preparations, every ancilla site
by the first check of its block; the SWAP gates of a walk cross only sites prepared earlier. -/
theorem injOK_lineRJ (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L} (hok : InjOK C R wl)
    (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog) :
    InjOK (lineRJ C R e) (regJ C R) (wlJ C R e wl) := by
  classical
  have hnd : (injCc C R).prog.Nodup := List.Nodup.of_map Prod.fst (injCc C R).nodup
  refine ⟨fun r' hr' => ?_, fun q hq => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    obtain ⟨L1, L2, hL⟩ := List.append_of_mem
      (Finset.mem_toList.mpr (Finset.mem_attach R ⟨r, hr⟩))
    have hprog : (injCc C R).prog = (L1.flatMap (encR C R)).map (encC C R) ++
        encC C R ((⟨r, hr⟩, .inl (0, 0)), .wait (inp C r)) ::
          (((encL.tail.map fun x => (((⟨r, hr⟩ : RQ C R), x.1), x.2.map (blk C r) (blk_inj C r)))
            ++ L2.flatMap (encR C R)).map (encC C R) ++
          ((BS5Tower.ftProg C.prog).map (gC C.prog)).map fun x => ((.inr x.1 : IL C R), x.2)) := by
      rw [injCc_prog, encAll, hL, List.flatMap_append, List.flatMap_cons, encR_cons]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      rfl
    obtain ⟨A', y', B', hc, hA', hy1, hy2⟩ := exists_conv_prog_eq (injCc C R)
      (LineBitTower.linePath (e26 e))
      (A := rawProg (LineBitTower.linePath (e26 e)) ((L1.flatMap (encR C R)).map (encC C R)))
      (y := (((.inl (⟨r, hr⟩, .inl (0, 0)) : IL C R), none), .wait (r, inS)))
      ((congrArg (rawProg (LineBitTower.linePath (e26 e))) hprog).trans
        ((rawProg_append _ _ _).trans (congrArg _ (rawProg_cons _ _ _))))
    have hy' : y' = (wlJ C R e wl (r, inS), .wait (r, inS)) := by
      rw [wlJ_inS C R e wl hr]
      exact Prod.ext (Subtype.ext hy1) hy2
    subst hy'
    refine ⟨A', B', hc, fun z hz hm => ?_⟩
    obtain ⟨x, hx, hx'⟩ := exists_of_mem_supp_rawProg (hA' z hz) hm
    obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r'', hr'', hx₂⟩ := List.mem_flatMap.mp hx₂
    have hxS := List.mem_map_of_mem (f := encC C R) hx₂
    obtain ⟨u, hu⟩ : ∃ u : Pos, ((r, inS) : C.Q × Fin 26) = (r''.val, (idx u).succ) := by
      rcases hx' with hs | ⟨a, b, h, hc', hw⟩
      · exact supp_encR C R hxS hs
      · exact walk_encR C R e hxS hc' hw
    have hnd' : (L1 ++ ⟨r, hr⟩ :: L2).Nodup := hL ▸ Finset.nodup_toList _
    exact (List.nodup_append.mp hnd').2.2 _ hr'' _ List.mem_cons_self
      (Subtype.ext (congrArg Prod.fst hu).symm)
  · refine (firstPrep_lineConv (injCc C R) (e26 e) q).mpr ?_
    refine firstPrep_rawProg _ ?_ fun A x B hD a b h hx hs => ?_
    · obtain ⟨c, i⟩ := q
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [injCc_prog]
        refine firstPrep_append_of_notMem (fun x hx hm => ?_)
          ((firstPrep_relab Sum.inr _ _).mpr (firstPrep_ftProg_anc c))
        obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hx
        obtain ⟨r, -, hx₂⟩ := List.mem_flatMap.mp hx₂
        obtain ⟨u, hu⟩ := supp_encR C R (List.mem_map_of_mem hx₂) hm
        exact Fin.succ_ne_zero _ (congrArg Prod.snd hu).symm
      · have e' : ((c, j.succ) : C.Q × Fin 26) = σB C.prog (.inl (c, idx.symm j)) := by
          simp [σB]
        have hn : (.inl (c, idx.symm j) : BQ C.prog) ∉ regN C R := by
          intro hm
          obtain ⟨r, hr, hre⟩ := (mem_regN C R).mp hm
          obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl_injective hre)
          refine hq (Finset.mem_image.mpr ⟨c, h1 ▸ hr, Prod.ext rfl ?_⟩)
          rw [inS, h2, Equiv.apply_symm_apply]
        rw [e']
        refine firstPrep_map_cmap _ ((injOK_next C R hok).fresh _ hn) fun _ _ u _ hu => ?_
        rcases u with ⟨q', p'⟩ | ⟨k, c'⟩
        · obtain ⟨h1, h2⟩ := Prod.mk.inj
            (show ((q', (idx p').succ) : C.Q × Fin 26) = (c, (idx (idx.symm j)).succ) from hu)
          rw [h1, idx.injective (Fin.succ_injective _ h2)]
        · exact absurd (congrArg Prod.snd
            (show ((k.val.2, 0) : C.Q × Fin 26) = (c, (idx (idx.symm j)).succ) from hu))
            (Fin.succ_ne_zero _).symm
    · have hxm : x ∈ (injCc C R).prog := by
        rw [hD]
        exact List.mem_append_right _ List.mem_cons_self
      rcases List.mem_append.mp (injCc_prog C R ▸ hxm) with hxe | hxf
      · obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hxe
        obtain ⟨r, hr, hx₂⟩ := List.mem_flatMap.mp hx₂
        have hxS := List.mem_map_of_mem (f := encC C R) hx₂
        obtain ⟨p, rfl⟩ := walk_encR C R e hxS hx hs
        obtain ⟨y, hy, hwy⟩ := exists_encS1 C R r p
        rw [map_encR] at hxS
        have hxS2 : encC C R x₂ ∈ encS2 C R r := (List.mem_append.mp hxS).resolve_left
          fun h' => ne_cnot_of_mem_encS1 C R h' h hx
        obtain ⟨L1, L2, hL⟩ := List.append_of_mem hr
        obtain ⟨Pre, Rest, hP⟩ : ∃ Pre Rest : List (IL C R × Op (C.Q × Fin 26)),
            (injCc C R).prog = Pre ++ (encS1 C R r ++ encS2 C R r) ++ Rest :=
          ⟨_, _, injCc_prog_eq C R hL⟩
        have hUV : (injCc C R).prog = (Pre ++ encS1 C R r) ++ (encS2 C R r ++ Rest) := by
          rw [hP]
          simp only [List.append_assoc]
          rfl
        exact ⟨y, mem_of_append_eq_append (hUV ▸ hnd) (hD.symm.trans hUV)
          (List.mem_append_right _ hy) (List.mem_append_left _ hxS2), hwy⟩
      · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hxf
        obtain ⟨A', B', hD'⟩ := List.append_of_mem hx'
        have h2 : (injCc C R).prog = ((encAll C R).map (encC C R) ++
            A'.map fun x => ((.inr x.1 : IL C R), x.2)) ++ ((.inr x'.1 : IL C R), x'.2) ::
              B'.map fun x => ((.inr x.1 : IL C R), x.2) := by
          rw [injCc_prog, hD']
          simp only [List.map_append, List.map_cons, List.append_assoc]
          rfl
        obtain ⟨hA, -, -⟩ := eq_of_decomp (injCc C R).nodup rfl hD h2
        obtain ⟨y, hy, hys⟩ := exists_before_walk_ft C e hNN
          (fun x₀ hx₀ _ _ _ hc q hq => exists_first_of_injOK hok hx₀ hc hq) hD' hx hs
        exact ⟨(.inr y.1, y.2), hA ▸ List.mem_append_right _ (List.mem_map_of_mem hy), hys⟩

end Level

end BS5Line

/-! ### The next level of the tower with injection, on the line -/

namespace BS5Inj

open BS5Line

section Levels

variable {Out : Type} {A : UCirc Out} {N : ℕ}

/-- **The next level on the line**: the line conversion of the compact injected circuit of the
level (the noisy encoders of the register, owned by the first location of their register
qubit, then the compact `FT` of the level), the bases chosen on the logical record, the decoder
of `FT` composed with that of the level, the input placed at the input sites. Its register is
the set of input sites of the register blocks, their first locations the encoder input
waits. -/
noncomputable def JLevel.lnext (X : JLevel A) (e : X.lv.B.Q ≃ Fin N) : JLevel A where
  lv :=
    { B := lineRJ (X.lv.slice 0) X.R e
      basK := fun κ => (lineRJ (X.lv.slice κ) X.R e).basis
      roK := fun κ => (lineRJ (X.lv.slice κ) X.R e).readout
      own := fun y => X.lv.own
        (Sum.elim (fun x => X.wl x.1.val) (fun s => owner X.lv.B.prog s) y.val.1)
      inp := liftMc X.lv.inp }
  R := regJ (X.lv.slice 0) X.R
  wl := wlJ (X.lv.slice 0) X.R e X.wl

/-- **The slices of the next level on the line are the line circuits of the slices.** -/
theorem JLevel.slice_lnext (X : JLevel A) (e : X.lv.B.Q ≃ Fin N) (κ : A.C.L → Bool) :
    (X.lnext e).lv.slice κ = lineRJ (X.lv.slice κ) X.R e := rfl

theorem JLevel.inp_lnext (X : JLevel A) (e : X.lv.B.Q ≃ Fin N) :
    (X.lnext e).lv.inp = liftMc X.lv.inp := rfl

/-- **The invariants pass to the next level on the line.** -/
theorem JGood.lnext {X : JLevel A} (hg : JGood X) (e : X.lv.B.Q ≃ Fin N)
    (hNN : LineNN e X.lv.B.prog) : JGood (X.lnext e) where
  ug :=
    { bas := fun κ κ' y h => by
        obtain ⟨⟨a | s, o⟩, hy⟩ := y
        · change bas (injBasis (X.lv.slice κ) X.R) false (.inl a, o) =
            bas (injBasis (X.lv.slice κ') X.R) false (.inl a, o)
          unfold bas
          split_ifs <;> rfl
        · change bas (injBasis (X.lv.slice κ) X.R) false (.inr s, o) =
            bas (injBasis (X.lv.slice κ') X.R) false (.inr s, o)
          unfold bas
          split_ifs
          · rfl
          · exact hg.ug.ft_bas κ κ' s h
      sorted := by
        let f : IL (X.lv.slice 0) X.R → ℕ := fun l => A.rk (X.lv.own
          (Sum.elim (fun x => X.wl x.1.val) (fun s => owner X.lv.B.prog s) l))
        have hs : (injProg (X.lv.slice 0) X.R).Pairwise fun x y => f x.1 ≤ f y.1 := by
          refine hg.sorted_next.imp fun {x y} hxy => ?_
          obtain ⟨a | a, _⟩ := x <;> obtain ⟨b | b, _⟩ := y <;> exact hxy
        have hs' : (injCc (X.lv.slice 0) X.R).prog.Pairwise fun x y => f x.1 ≤ f y.1 :=
          List.Pairwise.map _ (fun _ _ h => h) hs
        exact List.Pairwise.pmap (pairwise_rawProg _ _ f hs') _ fun _ _ _ _ h => h
      ro := fun κ κ' ρ ρ' i hκ hρ =>
        hg.ug.ft_ro κ κ' _ _ i hκ fun t ht => hρ (main (injCc (X.lv.slice 0) X.R) _ (.inr t)) ht
      inp := isDensity_liftMc hg.ug.inp }
  ok := injOK_lineRJ (X.lv.slice 0) X.R (hg.ok_slice 0) e hNN
  minr r hr l := by
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    rw [show (X.lnext e).wl (r0, inS) = _ from wlJ_inS (X.lv.slice 0) X.R e X.wl hr0]
    exact hg.minr r0 hr0 _

end Levels

end BS5Inj
