/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Sites
import FTQCLean.FT.Threshold.AGP.Attempts.ShapeCopies

/-!
# The simulation at encoded choices is the simulation at fixed choices: the programs

At fixed choices `c` a circuit `D` with selected attempts is the circuit `D^c` without choices
(`CSSTower.SelectCircuit.fix`). Its simulation `FT(D^c)` (`AGP.Compile.ft`) and the simulation
`FT(D)` with encoded choices (`AGP.Compile.ftS`) at encoded choices `c'` agreeing with `c`
(`AGP.Compile.EncCompat`) are the same circuit, up to the correspondences of the sites and qubits
of `FTQCLean.FT.Threshold.AGP.FixedChoices.Sites` (P. Aliferis, D. Gottesman and J. Preskill, §8.3).

The encoded choices of a location `x` of `D` are made after the last site of the part of `FT(D)`
replacing `x`, and they move the data blocks of the chosen attempts into the data blocks of the
slots. So at the encoded choices every site of that part acts on the data blocks renamed along the
moves of `D` after `x` (`AGP.Compile.encPerm`), which is how `D^c` renames the qubits of `x`.

## Main definitions

* `AGP.Compile.encPairs`: the encoded moves of a list of moves of `D`.
* `AGP.Compile.encMovesAt`: the moves of `FT(D)` after a site at encoded choices.

## Main statements

* `AGP.Compile.renSwaps_encPairs`: the renaming along the encoded moves renames the data blocks.
* `AGP.Compile.siteLoc_fix`, `AGP.Compile.siteOp_fix`: the locations of `FT(D^c)` are those of
  `FT(D)` on renamed qubits.
* `AGP.Compile.ftProg_fix`: **`FT(D)` at encoded choices is `FT(D^c)`**, sites and qubits
  relabelled.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6.
-/

namespace AGP

open CSSTower (FQ Lnk SelectCircuit Select Choice)

namespace Compile

/-! ### The encoded moves -/

section Enc

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))

/-- **The encoded moves**: a move `(s, a)` of `D` moves each qubit of the data block of `a` into
the qubit of the data block of `s` at its position. -/
def encPairs (ps : List (Q × Q)) : List (FQ P × FQ P) :=
  ps.flatMap fun p => List.ofFn fun i : Fin 7 => ((Sum.inl p.1, i), (Sum.inl p.2, i))

/-- The encoded moves of two lists of moves. -/
theorem encPairs_append (ps ps' : List (Q × Q)) :
    encPairs P (ps ++ ps') = encPairs P ps ++ encPairs P ps' :=
  List.flatMap_append ..

/-- The encoded moves of a concatenation of lists of moves. -/
theorem encPairs_flatMap {α : Type} (l : List α) (f : α → List (Q × Q)) :
    encPairs P (l.flatMap f) = l.flatMap fun a => encPairs P (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, encPairs_append, ih, List.flatMap_cons]

/-- **The encoded blocks of two lists of equal length, paired**, are the encoded moves of the
pairs. -/
theorem zip_encBlk {l₁ l₂ : List Q} (h : l₁.length = l₂.length) :
    (encBlk P l₁).zip (encBlk P l₂) = encPairs P (l₁.zip l₂) := by
  induction l₁ generalizing l₂ with
  | nil => rfl
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have e : ((List.ofFn fun i : Fin 7 => ((Sum.inl a, i) : FQ P)).zip
          (List.ofFn fun i : Fin 7 => ((Sum.inl b, i) : FQ P))) =
          List.ofFn fun i : Fin 7 => (((Sum.inl a, i) : FQ P), ((Sum.inl b, i) : FQ P)) := by
        apply List.ext_getElem <;> simp
      have e2 : encPairs P ((a, b) :: l₁.zip l₂) = (List.ofFn fun i : Fin 7 =>
          (((Sum.inl a, i) : FQ P), ((Sum.inl b, i) : FQ P))) ++ encPairs P (l₁.zip l₂) :=
        List.flatMap_cons ..
      rw [List.zip_cons_cons, e2, ← e, ← ih h, ← List.zip_append (by simp)]
      rfl

/-- The renaming of the data blocks is a homomorphism. -/
theorem encPerm_trans (π π' : Equiv.Perm Q) :
    encPerm P (π.trans π') = (encPerm P π).trans (encPerm P π') := by
  ext ⟨B, j⟩ : 1
  rcases B with q | b <;> rfl

/-- The renaming of the data blocks along the identity. -/
theorem encPerm_refl : encPerm P (Equiv.refl Q) = Equiv.refl (FQ P) := by
  ext ⟨B, j⟩ : 1
  rcases B with q | b <;> rfl

/-- One exchange of the encoded move `(s, a)` at the position `i`. -/
theorem swap_enc (s a : Q) (i : Fin 7) (B : CSSTower.BN Q L (Lnk P)) (j : Fin 7) :
    Equiv.swap ((Sum.inl a, i) : FQ P) (Sum.inl s, i) (B, j) =
      if j = i then encPerm P (Equiv.swap a s) (B, j) else (B, j) := by
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_left rfl]
    rcases B with q | b
    · change _ = ((Sum.inl (Equiv.swap a s q) : CSSTower.BN Q L (Lnk P)), j)
      by_cases hqa : q = a
      · subst hqa
        simp
      · by_cases hqs : q = s
        · subst hqs
          simp
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hqa]) (by simp [hqs]),
            Equiv.swap_apply_of_ne_of_ne hqa hqs]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
  · rw [ite_eq_right hj, Equiv.swap_apply_of_ne_of_ne (by simp [hj]) (by simp [hj])]

/-- The renaming along the encoded move `(s, a)` at some positions. -/
theorem renSwaps_enc_aux (s a : Q) (is : List (Fin 7)) (his : is.Nodup)
    (B : CSSTower.BN Q L (Lnk P)) (j : Fin 7) :
    CSSTower.renSwaps (is.map fun i => (((Sum.inl s, i) : FQ P), ((Sum.inl a, i) : FQ P))) (B, j) =
      if j ∈ is then encPerm P (Equiv.swap a s) (B, j) else (B, j) := by
  induction is generalizing B with
  | nil => rfl
  | cons i is ih =>
    rw [List.nodup_cons] at his
    rw [List.map_cons, CSSTower.renSwaps_cons, Equiv.trans_apply]
    dsimp only
    rw [swap_enc]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl, ite_eq_left List.mem_cons_self]
      change CSSTower.renSwaps _ ((Sum.map (Equiv.swap a s) id B : CSSTower.BN Q L (Lnk P)), j) = _
      rw [ih his.2, ite_eq_right his.1]
      rfl
    · rw [ite_eq_right hj, ih his.2]
      simp only [List.mem_cons, hj, false_or]

/-- The renaming along one encoded move renames the data blocks along the move. -/
theorem renSwaps_ofFn_enc (s a : Q) :
    CSSTower.renSwaps (List.ofFn fun i : Fin 7 => (((Sum.inl s, i) : FQ P),
      ((Sum.inl a, i) : FQ P))) = encPerm P (Equiv.swap a s) := by
  ext ⟨B, j⟩ : 1
  rw [List.ofFn_eq_map, renSwaps_enc_aux P s a _ (List.nodup_finRange 7),
    ite_eq_left (List.mem_finRange j)]

/-- **The renaming along the encoded moves renames the data blocks along the moves.** -/
theorem renSwaps_encPairs (ps : List (Q × Q)) :
    CSSTower.renSwaps (encPairs P ps) = encPerm P (CSSTower.renSwaps ps) := by
  induction ps with
  | nil => exact (encPerm_refl P).symm
  | cons p ps ih =>
    rw [encPairs, List.flatMap_cons, ← encPairs, CSSTower.renSwaps_append, ih,
      CSSTower.renSwaps_cons, encPerm_trans, renSwaps_ofFn_enc]

end Enc

/-! ### The locations of `FT(D^c)` -/

section Generic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- A location moved along two injective maps is the location moved along the composite. -/
theorem map_map_op {Q₁ Q₂ Q₃ : Type} (f : Q₁ → Q₂) (hf : Function.Injective f) (g : Q₂ → Q₃)
    (hg : Function.Injective g) (o : CSSTower.Op Q₁) :
    (o.map f hf).map g hg = o.map (g ∘ f) (hg.comp hf) := by
  cases o <;> rfl

/-- The gadget of a location does not depend on its qubits. -/
theorem gadOps_map {Q₁ Q₂ : Type} (b : Bool) (ι : Q₁ → Q₂) (hι : Function.Injective ι)
    (op : CSSTower.Op Q₁) : gadOps b (op.map ι hι) = gadOps b op := by
  cases op <;> rfl

/-- A list of the indices of a type of finite size, along an equality of sizes. -/
theorem map_finRange_finCongr {α : Type*} {n n' : ℕ} (h : n = n') (f : Fin n' → α) :
    (List.finRange n).map (f ∘ finCongr h) = (List.finRange n').map f := by
  subst h
  rfl

omit [DecidableEq Q] in
/-- The local locations of the gadget of `j` depend only on the location labelled `j`, up to its
qubits. -/
theorem gadOpAt_of_lookup {P P' : List (L × CSSTower.Op Q)} (β : L → Bool) {j : L}
    (π : Equiv.Perm Q) (h : P'.lookup j = (P.lookup j).map fun op => op.map π π.injective)
    (n : ℕ) : gadOpAt P' β j n = gadOpAt P β j n := by
  unfold gadOpAt
  rw [h]
  cases P.lookup j with
  | none => rfl
  | some op => simp only [Option.map_some, gadOps_map]

/-- The blocks of the gadget of a location. -/
theorem gadBlkAt_of_lookup {P : List (L × CSSTower.Op Q)} (β : L → Bool) {j : L}
    {op : CSSTower.Op Q} (h : P.lookup j = some op) : gadBlkAt P β j = gadBlk j (β j) op := by
  unfold gadBlkAt
  rw [h]

/-- Every location of the part of `FT(C)` replacing a location is the location of its site. -/
theorem snd_eq_siteLoc_of_mem_blockProg {P : List (L × CSSTower.Op Q)} {β : L → Bool}
    {zf : Lnk P → Bool} {y : L × CSSTower.Op Q} {z : Site P × CSSTower.Op (FQ P)}
    (hz : z ∈ blockProg P β zf y) : z.2 = siteLoc P β zf z.1 := by
  simp only [blockProg, List.mem_append, DagExRec.trailingECs, List.mem_flatMap] at hz
  obtain hy | ⟨q, -, hq⟩ := hz
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    rfl
  · split at hq
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq
      rfl
    · simp at hq

/-- The part of `FT(C)` replacing a location, from its sites. -/
theorem blockProg_eq_map {P : List (L × CSSTower.Op Q)} (β : L → Bool) (zf : Lnk P → Bool)
    (y : L × CSSTower.Op Q) : blockProg P β zf y =
      ((blockProg P β zf y).map Prod.fst).map fun s => (s, siteLoc P β zf s) := by
  rw [List.map_map]
  conv_lhs => rw [← List.map_id (blockProg P β zf y)]
  refine List.map_congr_left fun z hz => ?_
  rw [Function.comp_apply, ← snd_eq_siteLoc_of_mem_blockProg hz]
  rfl

/-- The sites of the part of `FT(C)` replacing a location: those of its gadget, then those of
the EC gadgets of its outgoing links. -/
theorem map_fst_blockProg {P : List (L × CSSTower.Op Q)} (β : L → Bool) (zf : Lnk P → Bool)
    (y : L × CSSTower.Op Q) : (blockProg P β zf y).map Prod.fst =
      (List.finRange _).map (DagExRec.Site.gad y.1) ++ y.2.supp.flatMap fun q =>
        if h : BitTower.IsLink (CSSTower.skel P) (y.1, q) then
          (List.finRange 142).map (DagExRec.Site.ec ⟨(y.1, q), h⟩) else [] := by
  rw [blockProg, List.map_append, gadProg_fst, DagExRec.trailingECs, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun q _ => ?_
  split
  · exact ecProg_fst β zf _
  · rfl

end Generic

/-! ### The circuit at fixed choices along a part with the same moves after it -/

section FixAux

variable {Out : Type} {C : SelectCircuit Out}

/-- A location moved along equal renamings. -/
theorem map_perm_congr {Q : Type} {π π' : Equiv.Perm Q} (h : π = π') (o : CSSTower.Op Q) :
    o.map π π.injective = o.map π' π'.injective := by
  subst h
  rfl

/-- **The circuit at fixed choices along a part of the program after every nonempty end of which
the same renaming is made**: the locations of the part are renamed along it. -/
theorem fixAux_append_of (c : Choice C.Q C.L) (π : Equiv.Perm C.Q)
    {T R : List (C.L × CSSTower.Op C.Q)}
    (h : ∀ T₁ T₂, T = T₁ ++ T₂ → T₂ ≠ [] → CSSTower.renSwaps (C.movesOf c (T₂ ++ R)) = π) :
    C.fixAux c (T ++ R) = T.map (fun z => (z.1, z.2.map π π.injective)) ++ C.fixAux c R := by
  induction T with
  | nil => rfl
  | cons z T ih =>
    have h0 : CSSTower.renSwaps (C.movesOf c (z :: (T ++ R))) = π :=
      h [] (z :: T) rfl (List.cons_ne_nil _ _)
    rw [List.cons_append, SelectCircuit.fixAux, map_perm_congr h0 z.2,
      ih fun T₁ T₂ e hne => h (z :: T₁) T₂ (by rw [e]; rfl) hne]
    rfl

end FixAux

variable {Out : Type} {D : SelectCircuit Out} (c : Choice D.Q D.L) (hS : D.IsSwitched)
  (hG : D.ChoiceGap) (zf : Lnk D.prog → Bool)

/-- The location of `D^c` at a label. -/
theorem lookup_fix {pre rest : List (D.L × CSSTower.Op D.Q)} {x : D.L × CSSTower.Op D.Q}
    (hsplit : D.prog = pre ++ x :: rest) :
    (D.fix c).prog.lookup x.1 =
      some (x.2.map (CSSTower.renSwaps (D.movesOf c (x :: rest))) (Equiv.injective _)) := by
  obtain ⟨pre', h⟩ := SelectCircuit.exists_fix_split c hsplit
  have hm : (x.1, x.2.map (CSSTower.renSwaps (D.movesOf c (x :: rest))) (Equiv.injective _)) ∈
      (D.fix c).prog := by
    rw [SelectCircuit.fix_prog, h]
    exact List.mem_append_right _ List.mem_cons_self
  exact lookup_eq_of_mem (D.fix c).nodup hm

/-- The blocks of the gadget of a location of `D^c`: those of the location of `D`, renamed. -/
theorem at7_gadBlk_map (j : D.L) (b : Bool) (op : CSSTower.Op D.Q) (π : Equiv.Perm D.Q) :
    at7 (gadBlk (Lk := Lnk (D.fix c).prog) j b (op.map π π.injective)) =
      fixQEquiv c hS hG ∘ encPerm D.prog π ∘ at7 (gadBlk (Lk := Lnk D.prog) j b op) := by
  funext n
  cases op with
  | prep q =>
    by_cases hn : n / 7 = 0 <;> simp [at7, gadBlk, CSSTower.Op.map, hn, CSSTower.gb] <;> rfl
  | cnot a a' h =>
    cases b <;> by_cases hn : n / 7 = 0 <;> simp [at7, gadBlk, CSSTower.Op.map, hn] <;> rfl
  | meas q =>
    simp [at7, gadBlk, CSSTower.Op.map]
    rfl
  | wait q =>
    simp [at7, gadBlk, CSSTower.Op.map]
    rfl

/-- The blocks of the EC gadget of a link of `D^c`: those of the link of `D`, renamed. -/
theorem at7_ecBlk_fix (k : Lnk D.prog) (π : Equiv.Perm D.Q)
    (hπ : D.renAt c k.val.1 = π) :
    at7 (ecBlk (L := D.L) (SelectCircuit.fixLink c hS hG k).val.2
        (SelectCircuit.fixLink c hS hG k)) =
      fixQEquiv c hS hG ∘ encPerm D.prog π ∘ at7 (ecBlk (L := D.L) k.val.2 k) := by
  funext n
  rw [SelectCircuit.fixLink_val, hπ]
  simp only [at7, Function.comp_apply]
  congr 1
  rcases n / 7 with _ | _ | _ | _ | _ | _ | m <;> rfl

/-- **The blocks of a site of `FT(D^c)`**: those of the site of `FT(D)`, with the data blocks
renamed along the moves of `D` after its location. -/
theorem at7_siteBlk_fix {pre rest : List (D.L × CSSTower.Op D.Q)} {x : D.L × CSSTower.Op D.Q}
    (hsplit : D.prog = pre ++ x :: rest) (s : Site D.prog) (hs : parent s = x.1) :
    at7 (siteBlk (D.fix c).prog (D.fix c).basis (fixSiteEquiv c hS hG s)) =
      (fixQEquiv c hS hG ∘ encPerm D.prog (CSSTower.renSwaps (D.movesOf c (x :: rest)))) ∘
        at7 (siteBlk D.prog D.basis s) := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · exact at7_ecBlk_fix c hS hG k _
      ((congrArg (D.renAt c) hs).trans (SelectCircuit.renAt_of_split c hsplit))
  · obtain rfl : j = x.1 := hs
    have e1 := gadBlkAt_of_lookup (P := (D.fix c).prog) (D.fix c).basis (lookup_fix c hsplit)
    have e2 := gadBlkAt_of_lookup (P := D.prog) D.basis
      (lookup_eq_of_mem D.nodup (SelectCircuit.mem_prog_of_split hsplit))
    exact (congrArg at7 e1).trans ((at7_gadBlk_map c hS hG x.1 (D.basis x.1) x.2 _).trans
      (congrArg (fun F => fixQEquiv c hS hG ∘ encPerm D.prog _ ∘ at7 F) e2.symm))

/-- **The AGP location of a site of `FT(D^c)` is that of the site of `FT(D)`.** -/
theorem siteOp_fix (s : Site D.prog) :
    siteOp (D.fix c).prog (D.fix c).basis (zf ∘ (SelectCircuit.fixLink c hS hG).symm)
        (fixSiteEquiv c hS hG s) = siteOp D.prog D.basis zf s := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · change ecOpAt _ _ _ e = ecOpAt _ _ k e
    simp only [ecOpAt, Function.comp_apply, Equiv.symm_apply_apply]
  · obtain ⟨π, hπ⟩ := exists_lookup_fixAux c D.prog j
    exact gadOpAt_of_lookup D.basis π hπ g

/-- **At a site of the part of `FT(D)` replacing `x`, `FT(D^c)` acts as `FT(D)`** with the data
blocks renamed along the moves of `D` after `x`, and the ancilla blocks of a link moved to the
corresponding link. -/
theorem siteLoc_fix {pre rest : List (D.L × CSSTower.Op D.Q)} {x : D.L × CSSTower.Op D.Q}
    (hsplit : D.prog = pre ++ x :: rest) (s : Site D.prog) (hs : parent s = x.1) :
    siteLoc (D.fix c).prog (D.fix c).basis (zf ∘ (SelectCircuit.fixLink c hS hG).symm)
        (fixSiteEquiv c hS hG s) =
      (siteLoc D.prog D.basis zf s).map
        (fixQEquiv c hS hG ∘ encPerm D.prog (CSSTower.renSwaps (D.movesOf c (x :: rest))))
        ((fixQEquiv c hS hG).injective.comp (Equiv.injective _)) :=
  (congrArg₂ Op.place (at7_siteBlk_fix c hS hG hsplit s hs) (siteOp_fix c hS hG zf s)).trans
    (Op.map_place _ _ _ _).symm

/-! ### The moves at the encoded choices -/

/-- The encoded choices made after a site of the part of `FT(D)` replacing `x`: those of `x` at
its last site, and none elsewhere. -/
theorem ftSel_of_parent {pre rest : List (D.L × CSSTower.Op D.Q)} {x : D.L × CSSTower.Op D.Q}
    (hsplit : D.prog = pre ++ x :: rest) {s : Site D.prog} (hs : parent s = x.1) :
    ftSel D.prog D.sel D.basis zf s =
      if (blockProg D.prog D.basis zf x).getLast?.map Prod.fst = some s then
        (D.sel x.1).map (encSel D.prog D.sel D.basis zf x) else [] := by
  have hF : ∀ y ∈ pre ++ rest, (if (blockProg D.prog D.basis zf y).getLast?.map Prod.fst = some s
      then (D.sel y.1).map (encSel D.prog D.sel D.basis zf y) else []) = [] := by
    intro y hy
    refine ite_eq_right fun h => ?_
    have hy' : y ∈ D.prog := by
      rw [hsplit]
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    have h1 : y.1 = x.1 := ((IsLast.spec (zf := zf) (x := y) ⟨hy', h⟩).1).symm.trans hs
    have h2 := CSSTower.fst_notMem_of_split D.nodup hsplit
    rcases List.mem_append.mp hy with hy | hy
    · exact h2.1 (h1 ▸ List.mem_map_of_mem hy)
    · exact h2.2 (h1 ▸ List.mem_map_of_mem hy)
  have e : ftSel D.prog D.sel D.basis zf s = (pre ++ x :: rest).flatMap fun y =>
      if (blockProg D.prog D.basis zf y).getLast?.map Prod.fst = some s then
        (D.sel y.1).map (encSel D.prog D.sel D.basis zf y) else [] :=
    congrArg (fun P => List.flatMap _ P) hsplit
  rw [e, List.flatMap_append, List.flatMap_cons,
    List.flatMap_eq_nil_iff.2 fun y hy => hF y (List.mem_append_left _ hy),
    List.flatMap_eq_nil_iff.2 fun y hy => hF y (List.mem_append_right _ hy), List.nil_append,
    List.append_nil]

/-- The sites of the part of `FT(D)` replacing a location are distinct. -/
theorem nodup_blockProg {pre rest : List (D.L × CSSTower.Op D.Q)} {x : D.L × CSSTower.Op D.Q}
    (hsplit : D.prog = pre ++ x :: rest) :
    ((blockProg D.prog D.basis zf x).map Prod.fst).Nodup := by
  have h := nodup_ftProgD (D := D) (zf := zf)
  have e : ftProg D.prog D.basis zf = (pre ++ x :: rest).flatMap (blockProg D.prog D.basis zf) :=
    congrArg (fun P => List.flatMap _ P) hsplit
  rw [e, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append] at h
  exact (List.nodup_append.1 (List.nodup_append.1 h).2.1).1

/-- **The moves of the encoded choices `c'` made after a location of `FT(D)`**: the moves of
`AGP.Compile.ftS` at `c'`, on the sites and qubits of `FT(D)`. -/
def encMovesAt (c' : Choice (FQ D.prog) (Site D.prog)) (z : Site D.prog × CSSTower.Op (FQ D.prog)) :
    List (FQ D.prog × FQ D.prog) :=
  (ftSel D.prog D.sel D.basis zf z.1).flatMap fun g => g.slot.zip (g.blk (c' g))

variable {c' : Choice (FQ D.prog) (Site D.prog)}

include hS in
/-- **The moves of the encoded choices made after `x`** are the encoded moves of the choices
`c` made after `x`. -/
theorem encMovesAt_last (hc : EncCompat c zf c') {pre rest : List (D.L × CSSTower.Op D.Q)}
    {x : D.L × CSSTower.Op D.Q} (hsplit : D.prog = pre ++ x :: rest)
    {z : Site D.prog × CSSTower.Op (FQ D.prog)}
    (hz : (blockProg D.prog D.basis zf x).getLast? = some z) :
    encMovesAt zf c' z = encPairs D.prog (D.movesAt c x) := by
  have hx := SelectCircuit.mem_prog_of_split hsplit
  have hs : parent z.1 = x.1 :=
    (mem_blockProg_fst (zf := zf) hx).1 (List.mem_map_of_mem (List.mem_of_getLast? hz))
  rw [encMovesAt, ftSel_of_parent zf hsplit hs, ite_eq_left (by rw [hz, Option.map_some]),
    List.flatMap_map, SelectCircuit.movesAt, encPairs_flatMap]
  refine List.flatMap_congr fun g hg => ?_
  have e1 : g.blk (c' (encSel D.prog D.sel D.basis zf x g)) = g.blk (c g) :=
    congrArg g.blk (Fin.ext (hc x hx g hg))
  change (encBlk D.prog g.slot).zip
    (encBlk D.prog (g.blk (c' (encSel D.prog D.sel D.basis zf x g)))) = _
  rw [e1, zip_encBlk _ ((hS x hx g hg).1 (c g)).symm]

include hS in
/-- The moves of the encoded choices made after a nonempty end of the part of `FT(D)` replacing
`x`. -/
theorem flatMap_encMovesAt (hc : EncCompat c zf c') {pre rest : List (D.L × CSSTower.Op D.Q)}
    {x : D.L × CSSTower.Op D.Q} (hsplit : D.prog = pre ++ x :: rest)
    {T₁ T : List (Site D.prog × CSSTower.Op (FQ D.prog))}
    (hT : blockProg D.prog D.basis zf x = T₁ ++ T) (hne : T ≠ []) :
    T.flatMap (encMovesAt zf c') = encPairs D.prog (D.movesAt c x) := by
  obtain ⟨T', z, rfl⟩ := (List.eq_nil_or_concat T).resolve_left hne
  rw [List.concat_eq_append] at hT ⊢
  rw [← List.append_assoc] at hT
  have hz : (blockProg D.prog D.basis zf x).getLast? = some z := by
    rw [hT, List.getLast?_concat]
  have hx := SelectCircuit.mem_prog_of_split hsplit
  have hnd := nodup_blockProg zf hsplit
  have h0 : T'.flatMap (encMovesAt zf c') = [] := by
    refine List.flatMap_eq_nil_iff.2 fun w hw => ?_
    have hw' : w ∈ blockProg D.prog D.basis zf x := by
      rw [hT]
      exact List.mem_append_left _ (List.mem_append_right _ hw)
    have hne' : w.1 ≠ z.1 :=
      CSSTower.fst_ne_of_split hnd hT (List.mem_append_right _ hw) List.mem_cons_self
    have hs : parent w.1 = x.1 := (mem_blockProg_fst (zf := zf) hx).1 (List.mem_map_of_mem hw')
    rw [encMovesAt, ftSel_of_parent zf hsplit hs, ite_eq_right]
    · rfl
    · rw [hz, Option.map_some]
      exact fun h => hne' (Option.some_inj.1 h).symm
  rw [List.flatMap_append, h0, List.nil_append, List.flatMap_singleton,
    encMovesAt_last c hS zf hc hsplit hz]

include hS in
/-- **The moves of the encoded choices made after the parts of `FT(D)` replacing an end of the
program of `D`** are the encoded moves of the choices `c` made after that end. -/
theorem flatMap_flatMap_encMovesAt (hc : EncCompat c zf c') {pre xs : List (D.L × CSSTower.Op D.Q)}
    (hsplit : D.prog = pre ++ xs) :
    (xs.flatMap (blockProg D.prog D.basis zf)).flatMap (encMovesAt zf c') =
      encPairs D.prog (D.movesOf c xs) := by
  rw [SelectCircuit.movesOf, List.flatMap_assoc, encPairs_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨A, R, rfl⟩ := List.append_of_mem hx
  have hsplit' : D.prog = (pre ++ A) ++ x :: R := by rw [hsplit, List.append_assoc]
  obtain ⟨s, hs, -⟩ := exists_last (zf := zf) (SelectCircuit.mem_prog_of_split hsplit')
  refine flatMap_encMovesAt c hS zf hc hsplit' (T₁ := []) rfl fun h => ?_
  rw [h] at hs
  simp at hs

/-! ### The program of `FT(D)` at the encoded choices -/

/-- **The sites of the part of `FT(D^c)` replacing a location** are those of the part of `FT(D)`
replacing it. -/
theorem map_fst_blockProg_fix {pre rest : List (D.L × CSSTower.Op D.Q)}
    {x : D.L × CSSTower.Op D.Q} (hsplit : D.prog = pre ++ x :: rest) :
    ((blockProg D.prog D.basis zf x).map Prod.fst).map (fixSiteEquiv c hS hG) =
      (blockProg (D.fixAux c D.prog) D.basis (zf ∘ (SelectCircuit.fixLink c hS hG).symm)
        (x.1, x.2.map (CSSTower.renSwaps (D.movesOf c (x :: rest))) (Equiv.injective _))).map
        Prod.fst := by
  have hgad : ((List.finRange _).map (DagExRec.Site.gad x.1)).map (fixSiteEquiv c hS hG) =
      (List.finRange (gadLen ((D.fixAux c D.prog).lookup x.1))).map
        (DagExRec.Site.gad (Lk := Lnk (D.fixAux c D.prog)) (Le := Fin 142)
          (Lg := fun j => Fin (gadLen ((D.fixAux c D.prog).lookup j))) x.1) := by
    rw [List.map_map]
    exact map_finRange_finCongr (gadLen_lookup_fix c x.1)
      (DagExRec.Site.gad (Lk := Lnk (D.fixAux c D.prog)) (Le := Fin 142)
        (Lg := fun j => Fin (gadLen ((D.fixAux c D.prog).lookup j))) x.1)
  have hec : (x.2.supp.flatMap fun q =>
      if h : BitTower.IsLink (CSSTower.skel D.prog) (x.1, q) then
        (List.finRange 142).map (DagExRec.Site.ec ⟨(x.1, q), h⟩) else []).map
        (fixSiteEquiv c hS hG) =
      (x.2.supp.map (CSSTower.renSwaps (D.movesOf c (x :: rest)))).flatMap fun q =>
        if h : BitTower.IsLink (CSSTower.skel (D.fixAux c D.prog)) (x.1, q) then
          (List.finRange 142).map (DagExRec.Site.ec (Le := Fin 142)
            (Lg := fun j => Fin (gadLen ((D.fixAux c D.prog).lookup j))) ⟨(x.1, q), h⟩)
        else [] := by
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun q _ => ?_
    have hq := SelectCircuit.isLink_fix_iff c hS hG x.1 q
    rw [SelectCircuit.renAt_of_split c hsplit] at hq
    by_cases h : BitTower.IsLink (CSSTower.skel D.prog) (x.1, q)
    · rw [dite_eq_left h, dite_eq_left (hq.1 h), List.map_map]
      refine List.map_congr_left fun e _ => ?_
      have e1 : D.renAt c x.1 q = CSSTower.renSwaps (D.movesOf c (x :: rest)) q :=
        congrArg (fun π : Equiv.Perm D.Q => π q) (SelectCircuit.renAt_of_split c hsplit)
      exact congrArg (fun k => DagExRec.Site.ec k e) (Subtype.ext (Prod.ext rfl e1))
    · rw [dite_eq_right h, dite_eq_right fun h' => h (hq.2 h')]
      rfl
  have hR := map_fst_blockProg (P := D.fixAux c D.prog) D.basis
    (zf ∘ (SelectCircuit.fixLink c hS hG).symm)
    (x.1, x.2.map (CSSTower.renSwaps (D.movesOf c (x :: rest))) (Equiv.injective _))
  rw [CSSTower.Op.supp_map] at hR
  rw [map_fst_blockProg, List.map_append, hR]
  exact congrArg₂ (· ++ ·) hgad hec

/-- **The part of `FT(D)` replacing `x`, at the encoded choices, is the part of `FT(D^c)`
replacing `x`**: its locations act on the data blocks renamed along the moves of `D` after `x`. -/
theorem map_blockProg_fix {pre rest : List (D.L × CSSTower.Op D.Q)} {x : D.L × CSSTower.Op D.Q}
    (hsplit : D.prog = pre ++ x :: rest) :
    (blockProg D.prog D.basis zf x).map (fun z => (fixSiteEquiv c hS hG z.1,
      (z.2.map (encPerm D.prog (CSSTower.renSwaps (D.movesOf c (x :: rest))))
        (Equiv.injective _)).map (fixQEquiv c hS hG) (fixQEquiv c hS hG).injective)) =
      blockProg (D.fixAux c D.prog) D.basis (zf ∘ (SelectCircuit.fixLink c hS hG).symm)
        (x.1, x.2.map (CSSTower.renSwaps (D.movesOf c (x :: rest))) (Equiv.injective _)) := by
  have hx := SelectCircuit.mem_prog_of_split hsplit
  have h1 : (blockProg D.prog D.basis zf x).map (fun z => (fixSiteEquiv c hS hG z.1,
      (z.2.map (encPerm D.prog (CSSTower.renSwaps (D.movesOf c (x :: rest))))
        (Equiv.injective _)).map (fixQEquiv c hS hG) (fixQEquiv c hS hG).injective)) =
      (((blockProg D.prog D.basis zf x).map Prod.fst).map (fixSiteEquiv c hS hG)).map fun s =>
        (s, siteLoc (D.fix c).prog (D.fix c).basis (zf ∘ (SelectCircuit.fixLink c hS hG).symm) s)
      := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun z hz => ?_
    dsimp only [Function.comp_apply]
    rw [snd_eq_siteLoc_of_mem_blockProg hz, map_map_op, siteLoc_fix c hS hG zf hsplit z.1
      ((mem_blockProg_fst (zf := zf) hx).1 (List.mem_map_of_mem hz))]
  rw [h1, map_fst_blockProg_fix c hS hG zf hsplit]
  exact (blockProg_eq_map D.basis _ _).symm

/-- `FT(D)` at the encoded choices, along the parts replacing an end of the program of `D`. -/
theorem fixAux_ftS_flatMap (hc : EncCompat c zf c') :
    ∀ (xs pre : List (D.L × CSSTower.Op D.Q)), D.prog = pre ++ xs →
      ((ftS D zf).fixAux c' (xs.flatMap (blockProg D.prog D.basis zf))).map (fun y =>
          (fixSiteEquiv c hS hG y.1, y.2.map (fixQEquiv c hS hG) (fixQEquiv c hS hG).injective)) =
        (D.fixAux c xs).flatMap (blockProg (D.fixAux c D.prog) D.basis
          (zf ∘ (SelectCircuit.fixLink c hS hG).symm))
  | [], _, _ => rfl
  | x :: xs, pre, hsplit => by
    have hsplit' : D.prog = (pre ++ [x]) ++ xs := by rw [hsplit, List.append_assoc]; rfl
    have hmv : ∀ T₁ T₂ : List (Site D.prog × CSSTower.Op (FQ D.prog)),
        blockProg D.prog D.basis zf x = T₁ ++ T₂ → T₂ ≠ [] →
        CSSTower.renSwaps ((T₂ ++ xs.flatMap (blockProg D.prog D.basis zf)).flatMap
          (encMovesAt zf c')) = encPerm D.prog (CSSTower.renSwaps (D.movesOf c (x :: xs))) := by
      intro T₁ T₂ hT hne
      rw [List.flatMap_append, flatMap_encMovesAt c hS zf hc hsplit hT hne,
        flatMap_flatMap_encMovesAt c hS zf hc hsplit', ← encPairs_append,
        ← SelectCircuit.movesOf_cons, renSwaps_encPairs]
    have h1 := fixAux_append_of (C := ftS D zf) c'
      (encPerm D.prog (CSSTower.renSwaps (D.movesOf c (x :: xs))))
      (T := blockProg D.prog D.basis zf x) (R := xs.flatMap (blockProg D.prog D.basis zf)) hmv
    have IH := fixAux_ftS_flatMap hc xs _ hsplit'
    have H := map_blockProg_fix c hS hG zf hsplit
    exact (congrArg (List.map _) h1).trans ((List.map_append ..).trans
      (congrArg₂ (· ++ ·) ((List.map_map ..).trans H) IH))

/-- **`FT(D)` at encoded choices agreeing with `c` is `FT(D^c)`**, its sites and qubits moved
along the correspondences `AGP.Compile.fixSiteEquiv` and `AGP.Compile.fixQEquiv`. -/
theorem ftProg_fix (hc : EncCompat c zf c') :
    ((ftS D zf).fixAux c' (ftS D zf).prog).map (fun y =>
        (fixSiteEquiv c hS hG y.1, y.2.map (fixQEquiv c hS hG) (fixQEquiv c hS hG).injective)) =
      (ft (D.fix c) (zf ∘ (SelectCircuit.fixLink c hS hG).symm)).prog :=
  fixAux_ftS_flatMap c hS hG zf hc D.prog [] rfl

end Compile

end AGP
