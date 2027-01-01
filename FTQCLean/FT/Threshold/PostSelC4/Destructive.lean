/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Ends
import FTQCLean.FT.Tower.CSS.Circuits.SteaneGadgets

/-!
# Destructive measurements through an ancilla

The postselected simulation (`PostSelC4.Compile.outcome_ft_of_accF`) runs circuits of the circuit
model of P. Aliferis, D. Gottesman and J. Preskill: every qubit begins with a preparation
(`CSSTower.Circuit.IsPrepInit`) and every measurement is destructive
(`CSSTower.Circuit.IsMeasDestructive`, arXiv:quant-ph/0504218, §§1–2). The second condition costs
nothing: a measurement of `q` that is followed by other locations on `q` is the measurement of an
ancilla of its own, prepared and coupled to `q` by a `CNOT` (`PostSelC4.Compile.measAnc`). Each
location `(l, op)` becomes three locations `(l, 0)`, `(l, 1)`, `(l, 2)` with the ancilla `l`: a
measurement of `q` in the basis `b` becomes the preparation of the ancilla in the basis `b`, the
`CNOT` between `q` and the ancilla whose direction the basis `b` sets, and the measurement of the
ancilla in the basis `b`, whose record is the record of `l`. Any other location acts as before at
`(l, 0)`, and the ancilla is prepared and waits.

The ideal outcome distribution does not change (`PostSelC4.Compile.lawOf_measAnc`), the circuit has
three times as many locations (`PostSelC4.Compile.card_L_measAnc`), every qubit still begins with a
preparation (`PostSelC4.Compile.isPrepInit_measAnc`), and every measurement is destructive
(`PostSelC4.Compile.isMeasDestructive_measAnc`).

The condition that every qubit begins with a preparation is part of the circuit model: the
outcomes of a qubit used before any preparation come from the frame semantics, not from a
physical circuit.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§1–2 (source lines
131, 182, 186, 315).
-/

open CSSTower
open scoped List

namespace PostSelC4.Compile

/-! ### The program -/

section Prog

variable {Q L : Type}

/-- The three locations replacing a location `op` that is not a measurement: `op` itself at
`(l, 0)`, then the preparation of the ancilla `l` and a wait on it. -/
def ancIdle (l : L) (op : CSSTower.Op Q) : List ((L × Fin 3) × CSSTower.Op (Q ⊕ L)) :=
  [((l, 0), op.map Sum.inl Sum.inl_injective), ((l, 1), .prep (.inr l)), ((l, 2), .wait (.inr l))]

/-- **The three locations replacing the location `(l, op)`**: a measurement of `q` becomes the
preparation of the ancilla `l`, the `CNOT` between `q` and the ancilla and the measurement of the
ancilla; any other location is kept, with the ancilla prepared and waiting. -/
def ancLocs (l : L) : CSSTower.Op Q → List ((L × Fin 3) × CSSTower.Op (Q ⊕ L))
  | .prep q => ancIdle l (.prep q)
  | .cnot a c h => ancIdle l (.cnot a c h)
  | .meas q =>
    [((l, 0), .prep (.inr l)), ((l, 1), .cnot (.inl q) (.inr l) Sum.inl_ne_inr),
      ((l, 2), .meas (.inr l))]
  | .wait q => ancIdle l (.wait q)

/-- The program with every location replaced by its three locations. -/
def ancProg (P : List (L × CSSTower.Op Q)) : List ((L × Fin 3) × CSSTower.Op (Q ⊕ L)) :=
  P.flatMap fun x => ancLocs x.1 x.2

theorem map_fst_ancLocs (l : L) (op : CSSTower.Op Q) :
    (ancLocs l op).map Prod.fst = [(l, 0), (l, 1), (l, 2)] := by
  cases op <;> rfl

theorem fst_fst_of_mem_ancLocs {l : L} {op : CSSTower.Op Q}
    {y : (L × Fin 3) × CSSTower.Op (Q ⊕ L)}
    (hy : y ∈ ancLocs l op) : y.1.1 = l := by
  have h : y.1 ∈ (ancLocs l op).map Prod.fst := List.mem_map_of_mem hy
  rw [map_fst_ancLocs] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> rw [h]

theorem nodup_ancProg {P : List (L × CSSTower.Op Q)} (hP : (P.map Prod.fst).Nodup) :
    ((ancProg P).map Prod.fst).Nodup := by
  induction P with
  | nil => simp [ancProg]
  | cons x P ih =>
    simp only [List.map_cons, List.nodup_cons] at hP
    have e : ancProg (x :: P) = ancLocs x.1 x.2 ++ ancProg P := rfl
    rw [e, List.map_append, List.nodup_append, map_fst_ancLocs]
    refine ⟨by simp, ih hP.2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy
    have h1 : y.1.1 = z.1 := fst_fst_of_mem_ancLocs hyz
    have h2 : y.1.1 = x.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h | h <;> rw [h]
    exact hP.1 (h2 ▸ h1 ▸ List.mem_map_of_mem hz)

theorem sublist_three_01 {α : Type*} (a b c : α) : [a, b] <+ [a, b, c] :=
  .cons_cons a (.cons_cons b (List.nil_sublist _))

theorem sublist_three_02 {α : Type*} (a b c : α) : [a, c] <+ [a, b, c] :=
  .cons_cons a ((List.Sublist.refl [c]).cons b)

theorem sublist_three_12 {α : Type*} (a b c : α) : [b, c] <+ [a, b, c] :=
  (List.Sublist.refl _).cons a

/-- A qubit of a location is a qubit of one of its three locations. -/
theorem exists_ancLocs_inl (l : L) (op : CSSTower.Op Q) {q : Q} (hq : q ∈ op.supp) :
    ∃ y ∈ ancLocs l op, Sum.inl q ∈ y.2.supp := by
  cases op with
  | meas q₀ =>
    obtain rfl : q = q₀ := by simpa [Op.supp] using hq
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Op.supp]⟩
  | prep q₀ => exact ⟨_, List.mem_cons_self, by simpa [Op.map, Op.supp] using hq⟩
  | cnot a c h => exact ⟨_, List.mem_cons_self, by simpa [Op.map, Op.supp] using hq⟩
  | wait q₀ => exact ⟨_, List.mem_cons_self, by simpa [Op.map, Op.supp] using hq⟩

/-- An ancilla is a qubit only of the locations of its own label. -/
theorem fst_fst_of_inr_mem {l : L} {op : CSSTower.Op Q} {y : (L × Fin 3) × CSSTower.Op (Q ⊕ L)}
    (hy : y ∈ ancLocs l op) {m : L} (hm : Sum.inr m ∈ y.2.supp) : m = l := by
  cases op <;>
    simp only [ancLocs, ancIdle, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
    rcases hy with rfl | rfl | rfl <;> simp_all [Op.map, Op.supp]

end Prog

/-! ### The circuit -/

variable {Out : Type}

/-- **The circuit with every measurement made on an ancilla of its own** (see the module
docstring): qubits `C.Q ⊕ C.L`, labels `C.L × Fin 3`, the basis of `(l, i)` that of `l`, and the
readout of `C` from the records of the labels `(l, 2)`. -/
abbrev measAnc (C : CSSTower.Circuit Out) : CSSTower.Circuit Out where
  Q := C.Q ⊕ C.L
  L := C.L × Fin 3
  prog := ancProg C.prog
  nodup := nodup_ancProg C.nodup
  complete y := by
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp (C.complete y.1)
    refine List.mem_map.mpr ?_
    have h : y ∈ (ancLocs x.1 x.2).map Prod.fst := by
      rw [map_fst_ancLocs, hxy]
      obtain ⟨l, i⟩ := y
      fin_cases i <;> simp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact ⟨z, List.mem_flatMap.mpr ⟨x, hx, hz⟩, rfl⟩
  basis y := C.basis y.1
  readout r := C.readout fun l => r (l, 2)

/-- **Three locations for every location.** -/
theorem card_L_measAnc (C : CSSTower.Circuit Out) :
    Fintype.card (measAnc C).L = 3 * Fintype.card C.L := by
  change Fintype.card (C.L × Fin 3) = _
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- One ancilla for every location. -/
theorem card_Q_measAnc (C : CSSTower.Circuit Out) :
    Fintype.card (measAnc C).Q = Fintype.card C.Q + Fintype.card C.L := by
  change Fintype.card (C.Q ⊕ C.L) = _
  rw [Fintype.card_sum]

/-! ### The ideal outcome distribution -/

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The three locations of `(l, op)` act as `op`** on the qubits of the circuit and on the
record of `l`, when the tape bit of `(l, 0)` is that of `l`. -/
theorem run_ancLocs (β : L → Bool) (l : L) (op : CSSTower.Op Q) (ω' : L × Fin 3 → Bool)
    {s : PSt Q L} {s' : PSt (Q ⊕ L) (L × Fin 3)} (hv : ∀ q, s'.v (.inl q) = s.v q)
    (hr : ∀ m, s'.r (m, 2) = s.r m) :
    (∀ q, (run (fun y => β y.1) (ancLocs l op) 0 ω' s').v (.inl q) =
      (step (β l) l op 0 (ω' (l, 0)) s).v q) ∧
    ∀ m, (run (fun y => β y.1) (ancLocs l op) 0 ω' s').r (m, 2) =
      (step (β l) l op 0 (ω' (l, 0)) s).r m := by
  cases op <;> cases hb : β l <;> refine ⟨fun q => ?_, fun m => ?_⟩ <;>
    simp [ancLocs, ancIdle, step, Op.map, Function.update_apply, hv, hr, hb] <;> grind

/-- **The program with ancillas runs as the program**, the tape bit of `l` being that of
`(l, 0)`. -/
theorem run_ancProg (β : L → Bool) (P : List (L × CSSTower.Op Q)) (ω' : L × Fin 3 → Bool)
    {s : PSt Q L} {s' : PSt (Q ⊕ L) (L × Fin 3)} (hv : ∀ q, s'.v (.inl q) = s.v q)
    (hr : ∀ m, s'.r (m, 2) = s.r m) :
    (∀ q, (run (fun y => β y.1) (ancProg P) 0 ω' s').v (.inl q) =
      (run β P 0 (fun l => ω' (l, 0)) s).v q) ∧
    ∀ m, (run (fun y => β y.1) (ancProg P) 0 ω' s').r (m, 2) =
      (run β P 0 (fun l => ω' (l, 0)) s).r m := by
  induction P generalizing s s' with
  | nil => exact ⟨hv, hr⟩
  | cons x P ih =>
    have e : ancProg (x :: P) = ancLocs x.1 x.2 ++ ancProg P := rfl
    rw [e, run_append, run_cons]
    obtain ⟨hv', hr'⟩ := run_ancLocs β x.1 x.2 ω' hv hr
    exact ih hv' hr'

end Run

/-- **The outcome of the circuit with ancillas** is that of the circuit, the tape bit of `l` being
that of `(l, 0)`. -/
theorem outcome_measAnc (C : CSSTower.Circuit Out) (ω' : (measAnc C).L → Bool) :
    (measAnc C).outcome 0 ω' = C.outcome 0 fun l => ω' (l, 0) := by
  have hx := (run_ancProg C.basis C.prog ω' (s := 0) (s' := 0) (fun _ => rfl) (fun _ => rfl)).2
  have hz := (run_ancProg (fun l => !C.basis l) C.prog ω' (s := 0) (s' := 0) (fun _ => rfl)
    (fun _ => rfl)).2
  change C.readout _ = C.readout _
  congr 1
  funext l
  change (if C.basis l then (run (fun y => !C.basis y.1) (ancProg C.prog) 0 ω' 0).r (l, 2)
      else (run (fun y => C.basis y.1) (ancProg C.prog) 0 ω' 0).r (l, 2)) =
    if C.basis l then (run (fun l => !C.basis l) C.prog 0 (fun l => ω' (l, 0)) 0).r l
      else (run C.basis C.prog 0 (fun l => ω' (l, 0)) 0).r l
  rw [hx, hz]

/-- **The ideal outcome distribution does not change.** -/
theorem lawOf_measAnc [DecidableEq Out] (C : CSSTower.Circuit Out) :
    lawOf ((measAnc C).outcome 0) = lawOf (C.outcome 0) := by
  let π : ((measAnc C).L → Bool) →+ (C.L → Bool) :=
    { toFun := fun ω' l => ω' (l, 0)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hπ : Function.Surjective π := fun ω => ⟨fun y => ω y.1, rfl⟩
  rw [← lawOf_comp_add π hπ 0 (C.outcome 0)]
  congr 1
  funext ω'
  rw [add_zero, outcome_measAnc]
  rfl

/-! ### The circuit model -/

section Model

variable (C : CSSTower.Circuit Out)

theorem isPrepAt_measAnc {y : (measAnc C).L × CSSTower.Op (measAnc C).Q}
    (hy : y ∈ (measAnc C).prog) :
    (measAnc C).isPrepAt y.1 = y.2.isPrep := by
  rw [isPrepAt_eq_lookup, AGP.Compile.lookup_eq_of_mem (measAnc C).nodup hy]
  rfl

variable {C}

/-- **Every location with ancillas that does not prepare acts on qubits used before it**: within
its three locations, or, on a qubit of `C`, at the location of `C` linked into it. -/
theorem exists_before_measAnc (hPI : C.IsPrepInit) {y : (measAnc C).L × CSSTower.Op (measAnc C).Q}
    (hy : y ∈ (measAnc C).prog) (hnp : y.2.isPrep = false) {x : (measAnc C).Q}
    (hx : x ∈ y.2.supp) :
    ∃ y₀ : (measAnc C).L × CSSTower.Op (measAnc C).Q,
      x ∈ y₀.2.supp ∧ [y₀, y] <+ (measAnc C).prog := by
  obtain ⟨⟨l, op⟩, hlop, hy'⟩ := List.mem_flatMap.mp hy
  have hsub : ∀ {a b}, [a, b] <+ ancLocs l op → [a, b] <+ (measAnc C).prog := fun h =>
    h.trans (sublist_flatMap_of_mem (f := fun x : C.L × CSSTower.Op C.Q => ancLocs x.1 x.2) hlop)
  -- a qubit of `C` at a location that does not prepare
  have hlink : ∀ {q : C.Q}, q ∈ op.supp → op.isPrep = false → ∀ {y' : (measAnc C).L × _},
      y' ∈ ancLocs l op → ∃ y₀ : (measAnc C).L × CSSTower.Op (measAnc C).Q,
        Sum.inl q ∈ y₀.2.supp ∧ [y₀, y'] <+ (measAnc C).prog := by
    intro q hq hop y' hy''
    have hp : C.isPrepAt l = false := by
      rw [isPrepAt_eq_lookup, AGP.Compile.lookup_eq_of_mem C.nodup hlop]
      exact hop
    obtain ⟨k, hk1, hk2⟩ := C.exists_link_cons hPI hlop hp hq
    obtain ⟨⟨l₀, op₀⟩, hx₀, he₀, hq₀⟩ := exists_mem_of_isLink k.property
    rw [hk2] at hq₀
    obtain ⟨y₀, hy₀, hq₀'⟩ := exists_ancLocs_inl l₀ op₀ hq₀
    have hlt := BitTower.lpos_lt_of_nextUse C.nodup_skel k.nextUse_eq
    rw [AGP.Compile.lpos_skel, AGP.Compile.lpos_skel, ← he₀, hk1] at hlt
    exact ⟨y₀, hq₀',
      pair_sublist_flatMap (f := fun x : C.L × CSSTower.Op C.Q => ancLocs x.1 x.2)
      (pair_sublist_of_lpos_lt C.nodup hx₀ hlop hlt) hy₀ hy''⟩
  cases op with
  | prep q =>
    simp only [ancLocs, ancIdle, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl
    · simp [Op.map, Op.isPrep] at hnp
    · simp [Op.isPrep] at hnp
    · obtain rfl : x = .inr l := by simpa [Op.supp] using hx
      exact ⟨_, by simp [Op.supp], hsub (sublist_three_12 _ _ _)⟩
  | cnot a c h =>
    simp only [ancLocs, ancIdle, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl
    · have hx' : x = .inl a ∨ x = .inl c := by simpa [Op.map, Op.supp] using hx
      rcases hx' with rfl | rfl
      · exact hlink (by simp [Op.supp]) rfl List.mem_cons_self
      · exact hlink (by simp [Op.supp]) rfl List.mem_cons_self
    · simp [Op.isPrep] at hnp
    · obtain rfl : x = .inr l := by simpa [Op.supp] using hx
      exact ⟨_, by simp [Op.supp], hsub (sublist_three_12 _ _ _)⟩
  | meas q =>
    simp only [ancLocs, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl
    · simp [Op.isPrep] at hnp
    · have hx' : x = .inl q ∨ x = .inr l := by simpa [Op.supp] using hx
      rcases hx' with rfl | rfl
      · exact hlink (by simp [Op.supp]) rfl (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ⟨_, by simp [Op.supp], hsub (sublist_three_01 _ _ _)⟩
    · obtain rfl : x = .inr l := by simpa [Op.supp] using hx
      exact ⟨_, by simp [Op.supp], hsub (sublist_three_02 _ _ _)⟩
  | wait q =>
    simp only [ancLocs, ancIdle, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl
    · obtain rfl : x = .inl q := by simpa [Op.map, Op.supp] using hx
      exact hlink (by simp [Op.supp]) rfl List.mem_cons_self
    · simp [Op.isPrep] at hnp
    · obtain rfl : x = .inr l := by simpa [Op.supp] using hx
      exact ⟨_, by simp [Op.supp], hsub (sublist_three_12 _ _ _)⟩

/-- **Every qubit still begins with a preparation.** -/
theorem isPrepInit_measAnc (hPI : C.IsPrepInit) : (measAnc C).IsPrepInit := by
  have hP := (measAnc C).nodup_skel
  intro x j hj
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((measAnc C).complete j)
  rw [isPrepAt_measAnc C hy]
  by_contra hnp
  have hmem : (y.1, y.2.toBit) ∈ skel (measAnc C).prog := List.mem_map.mpr ⟨y, hy, rfl⟩
  have hx : x ∈ y.2.supp := by
    have h := BitTower.mem_outs_of_firstUse hP hj
    rwa [BitTower.outs_eq_of_mem hP hmem, Op.supp_toBit] at h
  obtain ⟨y₀, hx₀, hsub⟩ := exists_before_measAnc hPI hy (by simpa using hnp) hx
  have hsub' : [(y₀.1, y₀.2.toBit), (y.1, y.2.toBit)] <+ skel (measAnc C).prog :=
    hsub.map fun z : (measAnc C).L × CSSTower.Op (measAnc C).Q => (z.1, z.2.toBit)
  refine firstUse_ne_of_sublist hP hsub' ?_ hj
  change x ∈ BitTower.HasSupp.supp y₀.2.toBit
  rw [Op.supp_toBit]
  exact hx₀

variable (C) in
/-- **Every measurement is destructive**: an ancilla is not used after its measurement. -/
theorem isMeasDestructive_measAnc : (measAnc C).IsMeasDestructive := by
  have hP := (measAnc C).nodup_skel
  rintro ⟨⟨j, x⟩, hk1, hk2⟩ hm
  change x ∈ BitTower.outs (skel (measAnc C).prog) j at hk1
  change (BitTower.nextUse (skel (measAnc C).prog) j x).isSome = true at hk2
  change (measAnc C).isMeasAt j = true at hm
  exfalso
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((measAnc C).complete j)
  have hmeas : y.2.isMeas = true := by
    obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem hy
    rwa [CSSTower.Circuit.isMeasAt_eq hsplit] at hm
  have hmem : (y.1, y.2.toBit) ∈ skel (measAnc C).prog := List.mem_map.mpr ⟨y, hy, rfl⟩
  have hx : x ∈ y.2.supp := by
    rwa [BitTower.outs_eq_of_mem hP hmem, Op.supp_toBit] at hk1
  obtain ⟨j'', hs''⟩ := Option.isSome_iff_exists.mp hk2
  obtain ⟨y'', hy'', rfl⟩ := List.mem_map.mp ((measAnc C).complete j'')
  have hmem'' : (y''.1, y''.2.toBit) ∈ skel (measAnc C).prog :=
    List.mem_map.mpr ⟨y'', hy'', rfl⟩
  have hx'' : x ∈ y''.2.supp := by
    have h := BitTower.mem_outs_of_nextUse hP hs''
    rwa [BitTower.outs_eq_of_mem hP hmem'', Op.supp_toBit] at h
  have hlt := BitTower.lpos_lt_of_nextUse hP hs''
  rw [AGP.Compile.lpos_skel, AGP.Compile.lpos_skel] at hlt
  -- the measurement is that of the ancilla of its label, at `(l, 2)`
  obtain ⟨⟨l, op⟩, hlop, hy'⟩ := List.mem_flatMap.mp hy
  obtain ⟨q, rfl, rfl⟩ : ∃ q, op = .meas q ∧ y = ((l, 2), .meas (.inr l)) := by
    cases op with
    | meas q =>
      simp only [ancLocs, List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with rfl | rfl | rfl
      · simp [Op.isMeas] at hmeas
      · simp [Op.isMeas] at hmeas
      · exact ⟨q, rfl, rfl⟩
    | _ =>
      simp only [ancLocs, ancIdle, List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with rfl | rfl | rfl <;> simp [Op.map, Op.isMeas] at hmeas
  obtain rfl : x = .inr l := by simpa [Op.supp] using hx
  -- a later location on the ancilla
  obtain ⟨⟨l'', op''⟩, hlop'', hy'''⟩ := List.mem_flatMap.mp hy''
  obtain rfl : l = l'' := fst_fst_of_inr_mem hy''' hx''
  obtain rfl : op'' = .meas q := by
    have h1 := AGP.Compile.lookup_eq_of_mem C.nodup hlop''
    have h2 := AGP.Compile.lookup_eq_of_mem C.nodup hlop
    exact Option.some_inj.mp (h1.symm.trans h2)
  have hsub : ∀ {a b}, [a, b] <+ ancLocs l (.meas q) → [a, b] <+ (measAnc C).prog := fun h =>
    h.trans (sublist_flatMap_of_mem (f := fun x : C.L × CSSTower.Op C.Q => ancLocs x.1 x.2) hlop)
  simp only [ancLocs, List.mem_cons, List.not_mem_nil, or_false] at hy'''
  rcases hy''' with rfl | rfl | rfl
  · exact lt_asymm hlt (lpos_lt_of_sublist (measAnc C).nodup (hsub (sublist_three_02 _ _ _)))
  · exact lt_asymm hlt (lpos_lt_of_sublist (measAnc C).nodup (hsub (sublist_three_12 _ _ _)))
  · exact lt_irrefl _ hlt

end Model

end PostSelC4.Compile
