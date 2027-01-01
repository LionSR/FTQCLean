/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.LeadingEC
import FTQCLean.FT.Threshold.AGP.Grid.Compile

/-!
# The classes of the blocks along the placed gadgets

In one picture an EC gadget of `AGP.Grid.ft` adds to the class of its block a class `x % 16` which
is a sum of values of its faults, and its record is the syndrome of the block plus values of its
faults (`AGP.Grid.ec_class`). A gadget adds values of its faults to the classes of its blocks and
copies the class of the control of a `CNOT` to its target (`AGP.Grid.gad_cnot` and the others).
These statements are the backward sweeps of the gadgets (`AGP.Grid.sweep_run_nat`), which the
kernel evaluates.

## Main definitions

* `AGP.Grid.cls`: the class of a word on a block.
* `AGP.Grid.ecVal`, `AGP.Grid.gadVal`: the values of the faults of an EC gadget and of a gadget.

## Main statements

* `AGP.Grid.ec_class`: one EC gadget.
* `AGP.Grid.gad_prep`, `AGP.Grid.gad_wait`, `AGP.Grid.gad_meas`, `AGP.Grid.gad_cnot`: the gadgets.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.2; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 12.3.
-/

open Finset

namespace AGP

namespace Grid

/-! ### Values of lists of numbers -/

theorem xsum_append (l l' : List ℕ) : xsum (l ++ l') = xsum l ^^^ xsum l' := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append, xsum_cons, ih, xsum_cons, Nat.xor_assoc]

theorem xsum_map_hom {φ : ℕ → ℕ} (h0 : φ 0 = 0) (h : ∀ a b, φ (a ^^^ b) = φ a ^^^ φ b)
    (l : List ℕ) : φ (xsum l) = xsum (l.map φ) := by
  induction l with
  | nil => exact h0
  | cons a l ih => rw [xsum_cons, h, ih, List.map_cons, xsum_cons]

theorem xsum_eq_zero {l : List ℕ} (h : ∀ x ∈ l, x = 0) : xsum l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [xsum_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

theorem xsum_map_xor {A : Type} (f f' : A → ℕ) (l : List A) :
    xsum (l.map fun a => f a ^^^ f' a) = xsum (l.map f) ^^^ xsum (l.map f') := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, xsum_cons, ih]
    ac_rfl

theorem nval_append (A B : List ℕ) (v : ℕ → Bool) :
    nval (A ++ B) v = nval A v ^^^ nval B fun n => v (A.length + n) := by
  unfold nval
  rw [List.length_append, List.range_add, List.map_append, xsum_append, List.map_map]
  congr 2
  · refine List.map_congr_left fun n hn => ?_
    rw [List.getD_append _ _ _ _ (List.mem_range.mp hn)]
  · refine List.map_congr_left fun n _ => ?_
    simp only [Function.comp_apply]
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem nval_map {φ : ℕ → ℕ} (h0 : φ 0 = 0) (h : ∀ a b, φ (a ^^^ b) = φ a ^^^ φ b)
    (B : List ℕ) (v : ℕ → Bool) : nval (B.map φ) v = φ (nval B v) := by
  unfold nval
  rw [xsum_map_hom h0 h, List.map_map, List.length_map]
  refine congrArg _ (List.map_congr_left fun n hn => ?_)
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa using hn)]
  split_ifs
  · rfl
  · exact h0.symm

theorem nval_replicate_zero (n : ℕ) (v : ℕ → Bool) : nval (List.replicate n 0) v = 0 := by
  refine xsum_eq_zero fun x hx => ?_
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
  simp

theorem nval_congr {E : List ℕ} {v v' : ℕ → Bool} (h : ∀ n < E.length, v n = v' n) :
    nval E v = nval E v' :=
  congrArg xsum (List.map_congr_left fun n hn => by rw [h n (List.mem_range.mp hn)])

/-! ### The class of a word -/

/-- The classes of the errors on the seven columns. -/
def labs : List ℕ := (List.range 7).map lab

/-- **The class of a word**: its syndrome, and its parity with weight `8`. -/
def cls (v : ℕ → Bool) : ℕ := nval labs v

theorem xsum_lt {m : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ m) : xsum l < 2 ^ m := by
  induction l with
  | nil => exact Nat.two_pow_pos m
  | cons a l ih =>
    exact Nat.xor_lt_two_pow (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem cls_lt (v : ℕ → Bool) : cls v < 16 := by
  refine xsum_lt (m := 4) fun x hx => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  have h : ∀ n < 7, labs.getD n 0 < 16 := by decide
  split_ifs
  · exact h n (by simpa [labs] using hn)
  · norm_num

theorem cls_congr {v v' : ℕ → Bool} (h : ∀ n < 7, v n = v' n) : cls v = cls v' :=
  nval_congr fun n hn => h n (by simpa [labs] using hn)

/-- A class with the syndrome copied to the record. -/
def cpy (c : ℕ) : ℕ := c ^^^ (c % 8) <<< 4

/-- The class of a control copied to the target. -/
def dbl (c : ℕ) : ℕ := c ^^^ c <<< 4

theorem cpy_xor (a b : ℕ) : cpy (a ^^^ b) = cpy a ^^^ cpy b := by
  simp only [cpy, xor_mod_eight, Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem dbl_xor (a b : ℕ) : dbl (a ^^^ b) = dbl a ^^^ dbl b := by
  simp only [dbl, Nat.shiftLeft_xor_distrib]
  ac_rfl

/-! ### The sweeps of the gadgets -/

/-- The numbers of the bits after an EC gadget: the class of the data. -/
def ecOut : List ℕ := labs ++ List.replicate 14 0

/-- The values of the locations of the EC gadget in the picture `p`. -/
def ecRows (p : Pic) (tw : Bool) : List Row := (sweep p ecOut (withRho (ecL tw))).2

/-- The locations of a gadget with the numbers of their records. -/
def withLab (l : List Ent) : List (Op × ℕ) := l.map fun e => (e.1, lab (fst e.1))

/-- The numbers of the bits after a gadget. -/
def gadOut {Q : Type} : CSSTower.Op Q → List ℕ
  | .prep _ | .wait _ => labs
  | .cnot _ _ _ => labs ++ labs.map (· <<< 4)
  | .meas _ => List.replicate 7 0

/-- The values of the locations of a list in the picture `p`, the numbers of the bits after it
being `E`. -/
def gadRows (p : Pic) (E : List ℕ) (l : List Ent) : List Row := (sweep p E (withLab l)).2

/-- The random bits of a list of values have no effect. -/
def tape0 (l : List Row) : Bool := l.all fun t => t.2.2.2 == 0

/-- A list of locations on the qubits below `n`. -/
def onQ (n : ℕ) (l : List Ent) : Bool := l.all fun e => decide (e.1.IsCSSOn n)

theorem ec_check : ∀ tw : Bool, onQ 21 (ecL tw) = true ∧ ∀ p ∈ [Pic.X, Pic.Z],
    (sweep p ecOut (withRho (ecL tw))).1 = labs.map cpy ++ List.replicate 14 0 ∧
      tape0 (ecRows p tw) = true := by
  decide +kernel

/-- The checks of the two gadgets of a preparation: the class of the block after it is the value of
the faults and of the random bits; the random bits have no effect in the picture of the basis, and
in the other picture they give together the logical operator. -/
theorem prep_check : ∀ tw b : Bool, ∀ d : Option (Fin 4), onQ 7 (prepG tw b d) = true ∧
    ∀ p ∈ [Pic.X, Pic.Z], (sweep p labs (withLab (prepG tw b d))).1 = List.replicate 7 0 ∧
      (p.basis b = false → tape0 (gadRows p labs (prepG tw b d)) = true) ∧
      (p.basis b = true → xsum ((gadRows p labs (prepG tw b d)).map (·.2.2.2)) = 8) := by
  decide +kernel

theorem meas_check : ∀ tw b : Bool, onQ 7 (measL tw b) = true ∧ ∀ p ∈ [Pic.X, Pic.Z],
    p.basis b = false →
    (sweep p (List.replicate 7 0) (withLab (measL tw b))).1 = labs ∧
      tape0 (gadRows p (List.replicate 7 0) (measL tw b)) = true := by
  decide +kernel

theorem wait_check : ∀ tw u : Bool, ∀ d : Option (Fin 4), onQ 7 (goL tw d u) = true ∧
    ∀ p ∈ [Pic.X, Pic.Z], (sweep p labs (withLab (goL tw d u))).1 = labs ∧
      tape0 (gadRows p labs (goL tw d u)) = true := by
  decide +kernel

theorem cnot_check : ∀ tw u : Bool, ∀ d : Fin 4, onQ 14 (cnotL tw d u) = true ∧
    ((sweep .X (labs ++ labs.map (· <<< 4)) (withLab (cnotL tw d u))).1 =
        labs.map dbl ++ labs.map (· <<< 4) ∧
      tape0 (gadRows .X (labs ++ labs.map (· <<< 4)) (cnotL tw d u)) = true) ∧
    (sweep .Z (labs ++ labs.map (· <<< 4)) (withLab (cnotL tw d u))).1 =
        labs ++ labs.map dbl ∧
      tape0 (gadRows .Z (labs ++ labs.map (· <<< 4)) (cnotL tw d u)) = true := by
  decide +kernel

/-! ### The run of a gadget -/

theorem zipWith_finRange {B D : Type} {n : ℕ} (f : Fin n → B → D) {l : List B}
    (hl : l.length = n) (d : B) :
    List.zipWith f (List.finRange n) l = (List.finRange n).map fun i => f i (l.getD i d) := by
  subst hl
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem map_get_finRange {B D : Type} (l : List B) (f : B → D) :
    (List.finRange l.length).map (fun i => f (l.get i)) = l.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- **The run of a gadget** `l` with the numbers `num` of its records. -/
theorem run_ents {X Lf : Type} [DecidableEq X] [DecidableEq Lf] {p : Pic} {E : List ℕ}
    {ι : ℕ → X} (hι : Set.InjOn ι (Set.Iio E.length)) (l : List Ent) (num : Op → ℕ)
    (hl : onQ E.length l = true) {lb : Fin l.length → Lf} (hlb : Function.Injective lb)
    {βf : Lf → Bool} (hβ : ∀ e, βf (lb e) = p.basis (l.get e).1.basis) (F : Lf → CSSTower.PF)
    (ω : Lf → Bool) (s : CSSTower.PSt X Lf) :
    let sw := sweep p E (l.map fun e => (e.1, num e.1))
    let s' := CSSTower.run βf ((List.finRange l.length).map fun e =>
      (lb e, (l.get e).1.place ι)) F ω s
    nval E (fun n => s'.v (ι n)) ^^^ xsum ((List.finRange l.length).map fun e =>
        if s'.r (lb e) then rd p ((l.get e).1, num (l.get e).1) else 0) =
      nval sw.1 (fun n => s.v (ι n)) ^^^ xsum ((List.finRange l.length).map fun e =>
        nev (sw.2.getD e.val (0, 0, 0, 0)) (F (lb e)) (ω (lb e))) := by
  have h := sweep_run_nat (p := p) hι lb (fun e => ((l.get e).1, num (l.get e).1)) βf F ω
    (as := List.finRange l.length) ((List.nodup_finRange _).map hlb) (fun e _ => hβ e)
    (fun e _ => by simpa using List.all_eq_true.mp hl _ (List.get_mem l e)) s
  have hmap := map_get_finRange l fun e => (e.1, num e.1)
  simp only [hmap] at h
  rw [zipWith_finRange _ (by rw [length_sweep_snd, List.length_map]) (0, 0, 0, 0)] at h
  exact h

theorem nev_of_tape0 {l : List Row} (h : tape0 l = true) (i : ℕ) (f : CSSTower.PF) (w : Bool) :
    nev (l.getD i (0, 0, 0, 0)) f w = nev (l.getD i (0, 0, 0, 0)) f false := by
  have h0 : (l.getD i (0, 0, 0, 0)).2.2.2 = 0 := by
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      simpa using List.all_eq_true.mp h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
  simp only [nev, h0, ite_self, Nat.xor_zero]

theorem mod_xor_split {m a b c d : ℕ} (h : a ^^^ b = c ^^^ d) (ha : a < 2 ^ m) (hc : c < 2 ^ m)
    (hb : b % 2 ^ m = 0) : a = c ^^^ d % 2 ^ m ∧ b >>> m = d >>> m := by
  constructor
  · have h1 := congrArg (· % 2 ^ m) h
    simp only [Nat.xor_mod_two_pow, hb, Nat.xor_zero, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hc] at h1
    exact h1
  · have h1 := congrArg (· >>> m) h
    simp only [Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_zero _ _ ha,
      Nat.shiftRight_eq_zero _ _ hc, Nat.zero_xor] at h1
    exact h1

theorem shl_xor (a b : ℕ) : (a ^^^ b) <<< 4 = a <<< 4 ^^^ b <<< 4 :=
  Nat.shiftLeft_xor_distrib

theorem split16 {a b c d G : ℕ} (h : a ^^^ b <<< 4 = c ^^^ d <<< 4 ^^^ G) (ha : a < 16)
    (hc : c < 16) : a = c ^^^ G % 16 ∧ b = d ^^^ G >>> 4 := by
  have h1 : a ^^^ b <<< 4 = c ^^^ (d <<< 4 ^^^ G) := by rw [h, Nat.xor_assoc]
  have hm : ∀ b : ℕ, (b <<< 4) % 2 ^ 4 = 0 := fun b => by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_mod_left _ _
  obtain ⟨h2, h3⟩ := mod_xor_split (m := 4) h1 ha hc (hm b)
  rw [Nat.xor_mod_two_pow, hm, Nat.zero_xor] at h2
  rw [Nat.shiftLeft_shiftRight, Nat.shiftRight_xor_distrib, Nat.shiftLeft_shiftRight] at h3
  exact ⟨h2, h3⟩

section Blocks

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  {β : L → Bool} {g : L → Option (Fin 4) × Bool} {tw : Bool}

/-- The word of the data block `q`. -/
def wd (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) (q : Q) (n : ℕ) : Bool :=
  s.v (Sum.inl q, Fin.ofNat 7 n)

/-- **The values of the faults of the EC gadget** of `k` in the picture `p`. -/
def ecVal (p : Pic) (φ : Site P β g tw → CSSTower.PF) (k : CSSTower.Lnk P) : ℕ :=
  xsum ((List.finRange _).map fun e =>
    nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) (φ (DagExRec.Site.ec k e)) false)

/-- The numbers of the bits after the gadget of the location `j`. -/
def gadOutAt (j : L) : List ℕ :=
  match P.lookup j with
  | some op => gadOut op
  | none => []

/-- **The values of the faults and of the random bits of the gadget** of `j` in the picture `p`. -/
def gadVal (p : Pic) (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool) (j : L) : ℕ :=
  xsum ((List.finRange _).map fun i =>
    nev ((gadRows p (gadOutAt (P := P) j) (gadAt P β g tw j)).getD i.val (0, 0, 0, 0))
      (φ (DagExRec.Site.gad j i)) (ω (DagExRec.Site.gad j i)))

variable (P β g tw) in
/-- The bases of the locations of `FT(C)` in the picture `p`. -/
def bas (p : Pic) (s : Site P β g tw) : Bool := p.basis (siteEnt P β g tw s).1.basis

theorem at7_injOn {X : Type} {B : ℕ → X} {m : ℕ} (hB : Set.InjOn B (Set.Iio m)) :
    Set.InjOn (Compile.at7 B) (Set.Iio (7 * m)) := by
  intro n hn n' hn' h
  simp only [Set.mem_Iio] at hn hn'
  have h1 : n / 7 = n' / 7 := hB (show n / 7 < m by omega) (show n' / 7 < m by omega)
    (congrArg Prod.fst h)
  have h2 : n % 7 = n' % 7 := congrArg (fun x => (Prod.snd x).val) h
  omega

theorem ecBlk_injOn (q : Q) (k : CSSTower.Lnk P) :
    Set.InjOn (ecBlk (L := L) q k) (Set.Iio 3) := by
  intro n hn n' hn' h
  simp only [Set.mem_Iio] at hn hn'
  interval_cases n <;> interval_cases n' <;> simp_all [ecBlk, CSSTower.eb]

theorem rho_mod (n : ℕ) : rho n % 16 = 0 := by
  by_cases h : n < 21
  · have h' : ∀ n < 21, rho n % 16 = 0 := by decide
    exact h' n h
  · rw [rho]
    all_goals omega

theorem rd_eq_or (p : Pic) (o : Op) (m : ℕ) : rd p (o, m) = 0 ∨ rd p (o, m) = m := by
  cases o <;> cases p <;> simp [rd, Pic.basis]

theorem ecRec_mod (p : Pic) (r : Site P β g tw → Bool) (k : CSSTower.Lnk P) :
    ecRec p r k % 2 ^ 4 = 0 := by
  rw [ecRec, xsum_map_hom (φ := (· % 2 ^ 4)) rfl fun a b => Nat.xor_mod_two_pow]
  refine xsum_eq_zero fun x hx => ?_
  rw [List.map_map] at hx
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  simp only [Function.comp_apply]
  split_ifs
  · rcases rd_eq_or p (ecAt tw e).1 (ecAt tw e).2 with h | h
    · simp [show rd p (ecAt tw e) = 0 from h]
    · rw [show rd p (ecAt tw e) = (ecAt tw e).2 from h]
      exact rho_mod _
  · rfl

/-- **One EC gadget** in the picture `p`: with the values `x` of its faults, the class of its block
changes by `x % 16`, and its record is the syndrome of the block before it plus the rest of `x`. -/
theorem ec_class (p : Pic) (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (k : CSSTower.Lnk P) (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    let s' := CSSTower.run (bas P β g tw p) (ecProg P β g tw k) φ ω s
    cls (wd s' k.val.2) = cls (wd s k.val.2) ^^^ ecVal p φ k % 16 ∧
      (ecRec p s'.r k >>> 4) % 8 = cls (wd s k.val.2) % 8 ^^^ (ecVal p φ k >>> 4) % 8 ∧
      ecRec p s'.r k >>> 7 = ecVal p φ k >>> 7 := by
  intro s'
  obtain ⟨hQ, hsw⟩ := ec_check tw
  obtain ⟨h1, h2⟩ := hsw p (by cases p <;> simp)
  have h := run_ents (p := p) (E := ecOut) (ι := Compile.at7 (ecBlk k.val.2 k))
    (at7_injOn (m := 3) (ecBlk_injOn k.val.2 k)) (ecL tw) (fun o => rho (fst o)) hQ
    (lb := DagExRec.Site.ec k) (fun _ _ h => (DagExRec.Site.ec_injective2 h).2)
    (βf := bas P β g tw p) (fun _ => rfl) φ ω s
  have hE : ∀ (F : ℕ → ℕ) (t : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)),
      nval (labs.map F ++ List.replicate 14 0)
        (fun n => t.v (Compile.at7 (ecBlk k.val.2 k) n)) = nval (labs.map F) (wd t k.val.2) := by
    intro F t
    rw [nval_append, nval_replicate_zero, Nat.xor_zero]
    refine nval_congr fun n hn => ?_
    have hn : n < 7 := by simpa [labs] using hn
    simp only [Compile.at7, wd, Nat.div_eq_of_lt hn, ecBlk]
  have hid : ecOut = labs.map id ++ List.replicate 14 0 := by rw [List.map_id]; rfl
  have h3 : (List.finRange (ecL tw).length).map (fun e =>
      nev ((ecRows p tw).getD e.val (0, 0, 0, 0)) (φ (DagExRec.Site.ec k e))
        (ω (DagExRec.Site.ec k e))) =
      (List.finRange (ecL tw).length).map (fun e => nev ((ecRows p tw).getD e.val (0, 0, 0, 0))
        (φ (DagExRec.Site.ec k e)) false) :=
    List.map_congr_left fun e _ => nev_of_tape0 h2 _ _ _
  have h4 : nval ecOut (fun n => s'.v (Compile.at7 (ecBlk k.val.2 k) n)) ^^^ ecRec p s'.r k =
      nval (labs.map cpy ++ List.replicate 14 0)
        (fun n => s.v (Compile.at7 (ecBlk k.val.2 k) n)) ^^^ ecVal p φ k := by
    rw [ecVal, ← h3, ← h1]
    exact h
  rw [hE, hid, hE, List.map_id, nval_map (φ := cpy) rfl cpy_xor] at h4
  change cls (wd s' k.val.2) ^^^ _ = cpy (cls (wd s k.val.2)) ^^^ _ at h4
  rw [cpy, Nat.xor_assoc] at h4
  obtain ⟨h5, h6⟩ := mod_xor_split (m := 4) h4 (cls_lt _) (cls_lt _) (ecRec_mod p _ k)
  have h7 : ((cls (wd s k.val.2) % 8) <<< 4) % 2 ^ 4 = 0 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_mod_left _ _
  have h8 : ((cls (wd s k.val.2) % 8) <<< 4) >>> 4 = cls (wd s k.val.2) % 8 :=
    Nat.shiftLeft_shiftRight _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [h5, Nat.xor_mod_two_pow, h7, Nat.zero_xor]
  · rw [h6, Nat.shiftRight_xor_distrib, h8, xor_mod_eight, Nat.mod_mod]
  · rw [show 7 = 4 + 3 from rfl, Nat.shiftRight_add, h6, Nat.shiftRight_xor_distrib, h8,
      Nat.shiftRight_xor_distrib, ← Nat.shiftRight_add,
      Nat.shiftRight_eq_zero (cls (wd s k.val.2) % 8) 3 (Nat.mod_lt _ (by norm_num)),
      Nat.zero_xor]

/-! ### The gadgets -/

section Gadgets

variable (hP : (P.map Prod.fst).Nodup) {j : L} {op : CSSTower.Op Q} (hj : (j, op) ∈ P)
include hP hj

omit [DecidableEq Q] in
theorem gadAt_eq : gadAt P β g tw j = gadE tw (β j) (g j) op := by
  rw [gadAt, Compile.lookup_eq_of_mem hP hj]

theorem gadBlkAt_eq : gadBlkAt P j = gadBlk op := by
  rw [gadBlkAt, Compile.lookup_eq_of_mem hP hj]

omit [DecidableEq Q] in
theorem gadOutAt_eq : gadOutAt (P := P) j = gadOut op := by
  rw [gadOutAt, Compile.lookup_eq_of_mem hP hj]

/-- The run of the gadget of the location `j`. -/
theorem gad_run (p : Pic) {E' : List ℕ} {m : ℕ} (hm : (gadOut op).length = 7 * m)
    (hB : Set.InjOn (gadBlk (L := L) (Lk := CSSTower.Lnk P) op) (Set.Iio m))
    (hQ : onQ (7 * m) (gadE tw (β j) (g j) op) = true)
    (hsw : (sweep p (gadOut op) (withLab (gadE tw (β j) (g j) op))).1 = E')
    (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    nval (gadOut op) (fun n => (CSSTower.run (bas P β g tw p) (gadProg P β g tw j) φ ω s).v
        (Compile.at7 (gadBlk op) n)) ^^^
      measRec p (CSSTower.run (bas P β g tw p) (gadProg P β g tw j) φ ω s).r j =
      nval E' (fun n => s.v (Compile.at7 (gadBlk op) n)) ^^^ gadVal p φ ω j := by
  have hA := gadAt_eq (β := β) (g := g) (tw := tw) hP hj
  have hBk : gadBlkAt P j = gadBlk op := gadBlkAt_eq hP hj
  have hO : gadOutAt (P := P) j = gadOut op := gadOutAt_eq hP hj
  have hβ : ∀ e, bas P β g tw p (DagExRec.Site.gad j e) =
      p.basis ((gadAt P β g tw j).get e).1.basis := fun _ => rfl
  have h := run_ents (p := p) (E := gadOut op) (ι := Compile.at7 (gadBlk op))
    (by rw [hm]; exact at7_injOn hB) (gadAt P β g tw j) (fun o => lab (fst o))
    (by rw [hA, hm]; exact hQ) (DagExRec.Site.gad_injective j) hβ φ ω s
  have hG : (List.finRange (gadAt P β g tw j).length).map (fun e => (DagExRec.Site.gad j e,
      ((gadAt P β g tw j).get e).1.place (Compile.at7 (gadBlk (Lk := CSSTower.Lnk P) op)))) =
      gadProg P β g tw j := by
    rw [gadProg]
    refine List.map_congr_left fun i _ => ?_
    rw [siteLoc, ← hBk]
    rfl
  rw [hG] at h
  rw [← hsw, ← hA]
  refine h.trans ?_
  rw [gadVal, hO]
  rfl

theorem gadVal_tape {p : Pic} (h : tape0 (gadRows p (gadOut op) (gadE tw (β j) (g j) op)) = true)
    (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool) :
    gadVal p φ ω j = gadVal p φ 0 j := by
  rw [← gadAt_eq hP hj, ← gadOutAt_eq hP hj] at h
  refine congrArg xsum (List.map_congr_left fun i _ => ?_)
  rw [nev_of_tape0 h, nev_of_tape0 h i.val _ ((0 : Site P β g tw → Bool) _)]

end Gadgets

theorem injOn_one {X : Type} (B : ℕ → X) : Set.InjOn B (Set.Iio 1) := by
  intro n hn n' hn' _
  simp only [Set.mem_Iio] at hn hn'
  omega

theorem nval_labs_at7 {op : CSSTower.Op Q} {q : Q}
    (h : gadBlk (L := L) (Lk := CSSTower.Lnk P) op 0 = Sum.inl q)
    (t : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    nval labs (fun n => t.v (Compile.at7 (gadBlk op) n)) = cls (wd t q) :=
  nval_congr fun n hn => by
    have hn : n < 7 := by simpa [labs] using hn
    simp only [Compile.at7, wd, Nat.div_eq_of_lt hn, h]

theorem measRec_eq_zero (hP : (P.map Prod.fst).Nodup) {j : L} {op : CSSTower.Op Q}
    (hj : (j, op) ∈ P) (p : Pic) (r : Site P β g tw → Bool)
    (h : ∀ e ∈ gadE tw (β j) (g j) op, rd p (e.1, lab (fst e.1)) = 0) : measRec p r j = 0 := by
  refine xsum_eq_zero fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  rw [h _ (gadAt_eq hP hj ▸ List.get_mem _ i), ite_self]

/-- No location of a list has a record read in a picture. -/
def noRec (l : List Ent) : Bool := l.all fun e => rd .X (e.1, 1) == 0 && rd .Z (e.1, 1) == 0

theorem rd_of_noRec {l : List Ent} (h : noRec l = true) (p : Pic) {e : Ent} (he : e ∈ l) (m : ℕ) :
    rd p (e.1, m) = 0 := by
  have h1 := List.all_eq_true.mp h e he
  revert h1
  cases e.1 <;> cases p <;> simp [rd, Pic.basis]

theorem noRec_check : ∀ tw u : Bool, (∀ d, noRec (goL tw d u) = true) ∧
    (∀ d, noRec (cnotL tw d u) = true) ∧ ∀ d, noRec (prepG tw u d) = true := by
  decide +kernel

variable (hP : (P.map Prod.fst).Nodup) {j : L}
include hP

/-- **The gadget of a preparation**: the class of the block is the value of the faults and of the
random bits. -/
theorem gad_prep {q : Q} (hj : (j, .prep q) ∈ P) (p : Pic) (φ : Site P β g tw → CSSTower.PF)
    (ω : Site P β g tw → Bool) (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    cls (wd (CSSTower.run (bas P β g tw p) (gadProg P β g tw j) φ ω s) q) = gadVal p φ ω j := by
  obtain ⟨hQ, hsw⟩ := prep_check tw (β j) (g j).1
  have h := gad_run (β := β) (g := g) (tw := tw) hP hj p (m := 1) rfl (injOn_one _) hQ
    (hsw p (by cases p <;> simp)).1 φ ω s
  simp only [nval_replicate_zero, Nat.zero_xor] at h
  rw [measRec_eq_zero hP hj p _ fun e he => rd_of_noRec ((noRec_check tw (β j)).2.2 _) p he _,
    Nat.xor_zero] at h
  rw [← h]
  exact (nval_labs_at7 rfl _).symm

/-- **The gadget of a wait or of a move.** -/
theorem gad_wait {q : Q} (hj : (j, .wait q) ∈ P) (p : Pic) (φ : Site P β g tw → CSSTower.PF)
    (ω : Site P β g tw → Bool) (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    cls (wd (CSSTower.run (bas P β g tw p) (gadProg P β g tw j) φ ω s) q) =
      cls (wd s q) ^^^ gadVal p φ 0 j := by
  obtain ⟨hQ, hsw⟩ := wait_check tw (g j).2 (g j).1
  obtain ⟨h1, h2⟩ := hsw p (by cases p <;> simp)
  have h := gad_run (β := β) (g := g) (tw := tw) hP hj p (m := 1) rfl (injOn_one _) hQ h1 φ ω s
  rw [measRec_eq_zero hP hj p _ fun e he => rd_of_noRec ((noRec_check tw (g j).2).1 _) p he _,
    Nat.xor_zero, gadVal_tape hP hj h2] at h
  exact ((nval_labs_at7 rfl _).symm.trans h).trans (congrArg (· ^^^ _) (nval_labs_at7 rfl _))

/-- **The measurement gadget**, in the picture of its basis: the record has the class of the block
plus the value of the faults. -/
theorem gad_meas {q : Q} (hj : (j, .meas q) ∈ P) {p : Pic} (hb : p.basis (β j) = false)
    (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    measRec p (CSSTower.run (bas P β g tw p) (gadProg P β g tw j) φ ω s).r j =
      cls (wd s q) ^^^ gadVal p φ 0 j := by
  obtain ⟨hQ, hsw⟩ := meas_check tw (β j)
  obtain ⟨h1, h2⟩ := hsw p (by cases p <;> simp) hb
  have h := gad_run (β := β) (g := g) (tw := tw) hP hj p (m := 1) rfl (injOn_one _) hQ h1 φ ω s
  rw [gadVal_tape hP hj h2] at h
  rw [show gadOut (CSSTower.Op.meas q) = List.replicate 7 0 from rfl, nval_replicate_zero,
    Nat.zero_xor] at h
  exact h.trans (congrArg (· ^^^ _) (nval_labs_at7 rfl _))

omit hP in
theorem nval_two {F F' : ℕ → ℕ} (h0 : F 0 = 0) (h : ∀ a b, F (a ^^^ b) = F a ^^^ F b)
    (h0' : F' 0 = 0) (h' : ∀ a b, F' (a ^^^ b) = F' a ^^^ F' b) {a c : Q} (hac : a ≠ c)
    (t : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    nval (labs.map F ++ labs.map F') (fun n => t.v (Compile.at7 (gadBlk (.cnot a c hac)) n)) =
      F (cls (wd t a)) ^^^ F' (cls (wd t c)) := by
  have e1 : nval labs (fun n => t.v (Compile.at7 (gadBlk (.cnot a c hac)) n)) = cls (wd t a) :=
    nval_labs_at7 (P := P) (op := .cnot a c hac) rfl t
  have h1 : (labs.map F).length = 7 := by simp [labs]
  have e2 : nval labs (fun n => t.v (Compile.at7 (gadBlk (.cnot a c hac))
      ((labs.map F).length + n))) = cls (wd t c) := by
    refine nval_congr fun n hn => ?_
    have hn : n < 7 := by simpa [labs] using hn
    rw [h1]
    simp only [Compile.at7, wd, show (7 + n) / 7 = 1 by omega, gadBlk]
    refine congrArg t.v (Prod.ext rfl (Fin.ext ?_))
    simp
  rw [nval_append, nval_map h0 h, nval_map h0' h', e1, e2]

omit hP in
theorem gadBlk_cnot_injOn {a c : Q} (hac : a ≠ c) :
    Set.InjOn (gadBlk (L := L) (Lk := CSSTower.Lnk P) (.cnot a c hac)) (Set.Iio 2) := by
  have h10 : gadBlk (L := L) (Lk := CSSTower.Lnk P) (.cnot a c hac) 1 ≠
      gadBlk (.cnot a c hac) 0 := fun h => hac (Sum.inl.inj h).symm
  intro n hn n' hn' h
  simp only [Set.mem_Iio] at hn hn'
  interval_cases n <;> interval_cases n'
  · rfl
  · exact absurd h.symm h10
  · exact absurd h h10
  · rfl

/-- **The gadget of a `CNOT`** in the `X` picture. -/
theorem gad_cnot_x {a c : Q} {hac : a ≠ c} (hj : (j, .cnot a c hac) ∈ P)
    (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    let s' := CSSTower.run (bas P β g tw .X) (gadProg P β g tw j) φ ω s
    cls (wd s' a) = cls (wd s a) ^^^ gadVal .X φ 0 j % 16 ∧
      cls (wd s' c) = cls (wd s c) ^^^ cls (wd s a) ^^^ gadVal .X φ 0 j >>> 4 := by
  intro s'
  obtain ⟨hQ, ⟨h1, h2⟩, -⟩ := cnot_check tw (g j).2 ((g j).1.getD 0)
  have h := gad_run (β := β) (g := g) (tw := tw) hP hj .X (m := 2) rfl
    (gadBlk_cnot_injOn hac) hQ h1 φ ω s
  rw [measRec_eq_zero hP hj .X _ fun e he =>
    rd_of_noRec ((noRec_check tw (g j).2).2.1 _) .X he _, Nat.xor_zero, gadVal_tape hP hj h2,
    nval_two (F := dbl) rfl dbl_xor rfl shl_xor hac,
    show gadOut (CSSTower.Op.cnot a c hac) = labs.map id ++ labs.map (· <<< 4) by
      rw [List.map_id]; rfl,
    nval_two (F := id) rfl (fun _ _ => rfl) rfl shl_xor hac] at h
  refine split16 (a := cls (wd s' a)) (b := cls (wd s' c)) (c := cls (wd s a))
    (d := cls (wd s c) ^^^ cls (wd s a)) (h.trans ?_) (cls_lt _) (cls_lt _)
  simp only [dbl, shl_xor]
  ac_rfl

/-- **The gadget of a `CNOT`** in the `Z` picture. -/
theorem gad_cnot_z {a c : Q} {hac : a ≠ c} (hj : (j, .cnot a c hac) ∈ P)
    (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) :
    let s' := CSSTower.run (bas P β g tw .Z) (gadProg P β g tw j) φ ω s
    cls (wd s' a) = cls (wd s a) ^^^ cls (wd s c) ^^^ gadVal .Z φ 0 j % 16 ∧
      cls (wd s' c) = cls (wd s c) ^^^ gadVal .Z φ 0 j >>> 4 := by
  intro s'
  obtain ⟨hQ, -, h1, h2⟩ := cnot_check tw (g j).2 ((g j).1.getD 0)
  have h := gad_run (β := β) (g := g) (tw := tw) hP hj .Z (m := 2) rfl
    (gadBlk_cnot_injOn hac) hQ h1 φ ω s
  rw [measRec_eq_zero hP hj .Z _ fun e he =>
    rd_of_noRec ((noRec_check tw (g j).2).2.1 _) .Z he _, Nat.xor_zero, gadVal_tape hP hj h2,
    show labs ++ labs.map dbl = labs.map id ++ labs.map dbl by rw [List.map_id],
    nval_two (F := id) rfl (fun _ _ => rfl) rfl dbl_xor hac,
    show gadOut (CSSTower.Op.cnot a c hac) = labs.map id ++ labs.map (· <<< 4) by
      rw [List.map_id]; rfl,
    nval_two (F := id) rfl (fun _ _ => rfl) rfl shl_xor hac] at h
  refine split16 (a := cls (wd s' a)) (b := cls (wd s' c)) (c := cls (wd s a) ^^^ cls (wd s c))
    (d := cls (wd s c)) (h.trans ?_) (cls_lt _)
    (Nat.xor_lt_two_pow (n := 4) (cls_lt _) (cls_lt _))
  simp only [dbl, id]
  ac_rfl

end Blocks

end Grid

end AGP
