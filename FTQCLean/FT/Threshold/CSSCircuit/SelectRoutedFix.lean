/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedBranch
import FTQCLean.FT.Threshold.CSSCircuit.SelectSwitchFirst

/-!
# The branches of the circuit with classical control at fixed choices

A branch of the circuit with classical control `CSSTower.SelectCircuit.routedCM` of a circuit with
selected attempts `D` exchanges, at every switch, the qubit `s` of a slot with the qubit `a` at its
position in the attempt chosen on the records of the branch (`CSSTower.SelectCircuit.rkprod`).
This file compares it with the branch of the circuit `D.fix c` at the choices `c` made on the
records of the branch, in which the chosen attempt is prepared on the slot itself
(`CSSTower.SelectCircuit.fix`). The two Kraus operators differ by a permutation of the qubits on
the left and by one that fixes `|0…0⟩` on the right, so the two branches have the same Born
probability (`CSSTower.SelectCircuit.routedProb_eq_branchProb`).

The comparison goes through the product in which the moves of a choice are made right after the
location of the choice (`CSSTower.SelectCircuit.vkprod`). In the circuit at the fixed choices it is
the product of the renamed locations (`CSSTower.SelectCircuit.kprod_fixAux_mul_isoM`). In the
circuit with classical control the move into `s` is made at the switch, the next use of `s`; in
between neither `s` nor `a` is used, provided the switch comes before every later use of `a`
(`CSSTower.SelectCircuit.SwitchFirst`). The moves made but not yet switched
(`CSSTower.SelectCircuit.pendOf`) give the permutation between the two products
(`CSSTower.SelectCircuit.rkprodC_eq_isoM_mul_vkprod`).

## Main definitions

* `CSSTower.SelectCircuit.rkprodC`: the Kraus operator of a branch with the switches of fixed
  choices.
* `CSSTower.SelectCircuit.vkprod`: the Kraus operator of a branch with the moves made right after
  the choices.
* `CSSTower.SelectCircuit.pendOf`: the moves made but not yet switched.

## Main statements

* `CSSTower.SelectCircuit.rkprod_eq_rkprodC`: a branch switches at the choices made on its record.
* `CSSTower.SelectCircuit.routedProb_eq_branchProb`: **a branch of the circuit with classical
  control has the Born probability of the branch of the circuit at the choices made on its
  record.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset Matrix

namespace CSSTower

open BitTower HilbertMB HilbertMB.Kit MInj

/-! ### Renamings along moves -/

section Swaps

variable {Q : Type} [DecidableEq Q]

/-- A permutation fixing two qubits commutes with their exchange. -/
theorem perm_swap_comm {f : Equiv.Perm Q} {a b : Q} (ha : f a = a) (hb : f b = b) (q : Q) :
    f (Equiv.swap a b q) = Equiv.swap a b (f q) := by
  by_cases hqa : q = a
  · rw [hqa, Equiv.swap_apply_left, hb, ha, Equiv.swap_apply_left]
  by_cases hqb : q = b
  · rw [hqb, Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hqa hqb, Equiv.swap_apply_of_ne_of_ne
    (fun h => hqa (f.injective (h.trans ha.symm))) (fun h => hqb (f.injective (h.trans hb.symm)))]

omit [DecidableEq Q] in
/-- The qubits of a list of moves, one more move in front. -/
theorem nodup_pairs_cons {ps : List (Q × Q)} {p : Q × Q} :
    ((p :: ps).map Prod.fst ++ (p :: ps).map Prod.snd).Nodup ↔
      p.1 ≠ p.2 ∧ p.1 ∉ ps.map Prod.fst ++ ps.map Prod.snd ∧
        p.2 ∉ ps.map Prod.fst ++ ps.map Prod.snd ∧ (ps.map Prod.fst ++ ps.map Prod.snd).Nodup := by
  have hp : List.Perm ((p :: ps).map Prod.fst ++ (p :: ps).map Prod.snd)
      (p.1 :: p.2 :: (ps.map Prod.fst ++ ps.map Prod.snd)) :=
    List.Perm.cons _ List.perm_middle
  rw [hp.nodup_iff, List.nodup_cons, List.nodup_cons, List.mem_cons]
  tauto

omit [DecidableEq Q] in
/-- The qubits of two lists of moves, in the order of the lists. -/
theorem perm_pairs_append (ps M : List (Q × Q)) :
    List.Perm ((ps ++ M).map Prod.fst ++ (ps ++ M).map Prod.snd)
      ((ps.map Prod.fst ++ ps.map Prod.snd) ++ (M.map Prod.fst ++ M.map Prod.snd)) := by
  simp only [List.map_append, List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

/-- **A permutation fixing the qubits of some moves commutes with the renaming along them.** -/
theorem renSwaps_comm {ps : List (Q × Q)} {f : Equiv.Perm Q}
    (hf : ∀ q ∈ ps.map Prod.fst ++ ps.map Prod.snd, f q = q) (q : Q) :
    f (renSwaps ps q) = renSwaps ps (f q) := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih =>
    have hf' : ∀ q ∈ ps.map Prod.fst ++ ps.map Prod.snd, f q = q := fun q hq => hf q (by
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hq ⊢
      tauto)
    rw [renSwaps_cons, Equiv.trans_apply, Equiv.trans_apply, ih hf',
      perm_swap_comm (a := p.2) (b := p.1) (hf _ (by simp)) (hf _ (by simp))]

/-- **The renaming along moves with distinct qubits is an involution.** -/
theorem renSwaps_renSwaps {ps : List (Q × Q)} (hnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup)
    (q : Q) : renSwaps ps (renSwaps ps q) = q := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨-, h1, h2, hnd'⟩ := nodup_pairs_cons.mp hnd
    have hfix : ∀ q ∈ ps.map Prod.fst ++ ps.map Prod.snd, Equiv.swap p.2 p.1 q = q :=
      fun q hq => Equiv.swap_apply_of_ne_of_ne (fun e => h2 (e ▸ hq)) (fun e => h1 (e ▸ hq))
    rw [renSwaps_cons, Equiv.trans_apply, Equiv.trans_apply, renSwaps_comm hfix, ih hnd',
      Equiv.swap_apply_self]

/-- **Moves after moves with disjoint qubits undo themselves.** -/
theorem renSwaps_append_renSwaps {ps M : List (Q × Q)}
    (hnd : ((ps ++ M).map Prod.fst ++ (ps ++ M).map Prod.snd).Nodup) (q : Q) :
    renSwaps (ps ++ M) (renSwaps M q) = renSwaps ps q := by
  obtain ⟨-, hM, hd⟩ := List.nodup_append.mp ((perm_pairs_append ps M).nodup_iff.mp hnd)
  have hfix : ∀ q ∈ M.map Prod.fst ++ M.map Prod.snd, renSwaps ps q = q := fun q hq =>
    renSwaps_of_notMem (fun h => hd q (List.mem_append_left _ h) q hq rfl)
      (fun h => hd q (List.mem_append_right _ h) q hq rfl)
  rw [renSwaps_append, Equiv.trans_apply, renSwaps_comm hfix, renSwaps_renSwaps hM]

/-- **Dropping one move from the renaming exchanges its two qubits afterwards**, when the qubits of
the moves are distinct; `b` keeps exactly the moves from another slot qubit. -/
theorem renSwaps_filter {ps : List (Q × Q)} (hnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup)
    {p : Q × Q} (hp : p ∈ ps) (b : Q × Q → Bool) (hb : ∀ p' ∈ ps, b p' = false ↔ p'.1 = p.1)
    (q : Q) : renSwaps (ps.filter b) q = Equiv.swap p.1 p.2 (renSwaps ps q) := by
  induction ps generalizing q with
  | nil => exact absurd hp List.not_mem_nil
  | cons p' ps ih =>
    obtain ⟨-, h1, h2, hnd'⟩ := nodup_pairs_cons.mp hnd
    have hfst : ∀ p'' ∈ ps, p''.1 ≠ p'.1 := fun p'' hp'' e => h1 (by
      rw [← e]
      exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hp''))
    by_cases hpp : p' = p
    · have hb' : b p' = false := (hb p' List.mem_cons_self).mpr (by rw [hpp])
      have hall : ∀ p'' ∈ ps, b p'' = true := fun p'' hp'' => by
        cases h : b p''
        · exact absurd ((hb p'' (List.mem_cons_of_mem _ hp'')).mp h) (by
            rw [← hpp]
            exact hfst p'' hp'')
        · rfl
      have hfix : ∀ q ∈ ps.map Prod.fst ++ ps.map Prod.snd, Equiv.swap p'.2 p'.1 q = q :=
        fun q hq => Equiv.swap_apply_of_ne_of_ne (fun e => h2 (e ▸ hq)) (fun e => h1 (e ▸ hq))
      rw [List.filter_cons_of_neg (by simp [hb']), List.filter_eq_self.mpr hall, renSwaps_cons,
        Equiv.trans_apply, ← hpp, ← renSwaps_comm hfix, Equiv.swap_comm p'.1 p'.2,
        Equiv.swap_apply_self]
    · have hp' : p ∈ ps := (List.mem_cons.mp hp).resolve_left (Ne.symm hpp)
      have hb' : b p' = true := by
        cases h : b p'
        · exact absurd ((hb p' List.mem_cons_self).mp h) fun e =>
            hfst p hp' e.symm
        · rfl
      rw [List.filter_cons_of_pos hb', renSwaps_cons, renSwaps_cons, Equiv.trans_apply,
        Equiv.trans_apply, ih hnd' hp' (fun p'' hp'' => hb p'' (List.mem_cons_of_mem _ hp''))]

end Swaps

/-! ### Isometries along permutations -/

section Iso

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- A basis state of one qubit extended by `0`. -/
theorem ext_single {R : Type} [DecidableEq R] {κ : R → Q} (hκ : Function.Injective κ) (r : R)
    (c : F2) : ext κ (Pi.single r c) = Pi.single (κ r) c := by
  funext z
  by_cases hz : z ∈ Set.range κ
  · obtain ⟨r', rfl⟩ := hz
    rw [show ext κ (Pi.single r c) (κ r') = (ext κ (Pi.single r c) ∘ κ) r' from rfl, ext_comp hκ]
    by_cases h : r' = r
    · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (hκ.ne h)]
  · rw [ext_off _ hz, Pi.single_eq_of_ne fun h => hz ⟨r, h.symm⟩]

omit [Fintype Q] [DecidableEq Q] in
/-- The zero state extended by `0`. -/
theorem ext_zero_of_injective {R : Type} {κ : R → Q} (hκ : Function.Injective κ) :
    ext κ (0 : R → F2) = 0 := by
  funext z
  by_cases hz : z ∈ Set.range κ
  · obtain ⟨r, rfl⟩ := hz
    exact congrFun (ext_comp hκ 0) r
  · exact ext_off _ hz

omit [Fintype Q] [DecidableEq Q] in
/-- Extending along two injective maps in turn. -/
theorem ext_comp_ext {R S : Type} {f : R → S} {g : S → Q} (hf : Function.Injective f)
    (hg : Function.Injective g) (t : R → F2) : ext (g ∘ f) t = ext g (ext f t) := by
  funext z
  by_cases hz : z ∈ Set.range g
  · obtain ⟨s, rfl⟩ := hz
    rw [show ext g (ext f t) (g s) = (ext g (ext f t) ∘ g) s from rfl, ext_comp hg]
    by_cases hs : s ∈ Set.range f
    · obtain ⟨r, rfl⟩ := hs
      rw [show ext (g ∘ f) t (g (f r)) = (ext (g ∘ f) t ∘ (g ∘ f)) r from rfl,
        ext_comp (hg.comp hf), show ext f t (f r) = (ext f t ∘ f) r from rfl, ext_comp hf]
    · rw [ext_off _ hs, ext_off]
      rintro ⟨r, hr⟩
      exact hs ⟨r, hg hr⟩
  · rw [ext_off _ hz, ext_off]
    rintro ⟨r, rfl⟩
    exact hz ⟨f r, rfl⟩

omit [DecidableEq Q] in
/-- **The isometry along two injective maps in turn is the product of the two.** -/
theorem isoM_comp {R S : Type} [Fintype S] [DecidableEq S]
    {f : R → S} {g : S → Q} (hf : Function.Injective f) (hg : Function.Injective g) :
    isoM (g ∘ f) = isoM g * isoM f := by
  ext x t
  rw [Matrix.mul_apply, Finset.sum_eq_single (ext f t) (fun u _ hu => by simp [isoM, hu])
    fun h => absurd (mem_univ _) h]
  simp [isoM, ext_comp_ext hf hg]

/-- The isometry along a map that is a composite pointwise. -/
theorem isoM_comp_of_eq {f g h : Q → Q} (hf : Function.Injective f) (hg : Function.Injective g)
    (e : ∀ q, h q = g (f q)) : isoM h = isoM g * isoM f := by
  rw [show h = g ∘ f from funext e]
  exact isoM_comp hf hg

omit [DecidableEq Q] in
/-- The isometry along the identity is the identity. -/
theorem isoM_id : isoM (id : Q → Q) = 1 := by
  ext x t
  have h : ext (id : Q → Q) t = t := ext_comp Function.injective_id t
  simp [isoM, h, Matrix.one_apply]

/-- The isometry along a permutation keeps `|0…0⟩`. -/
theorem isoM_mul_single_zero (σ : Equiv.Perm Q) :
    isoM ⇑σ * Matrix.single (0 : Q → F2) (0 : Q → F2) (1 : ℂ) = Matrix.single 0 0 1 := by
  ext x t
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Q → F2)
    (fun u _ hu => by simp [Ne.symm hu]) fun h => absurd (mem_univ _) h]
  by_cases hx : x = 0
  · subst hx
    by_cases ht : t = 0
    · subst ht
      simp [isoM, ext_zero_of_injective σ.injective]
    · simp [isoM, ext_zero_of_injective σ.injective, Ne.symm ht]
  · simp [isoM, ext_zero_of_injective σ.injective, Matrix.single_apply, hx, Ne.symm hx]

/-- **A permutation on the left and one on the right keep the squared norm of the image of
`|0…0⟩`.** -/
theorem sum_normSq_isoM_mul {Out : Type} (C : Circuit Out) (π σ : Equiv.Perm C.Q)
    (K : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    ∑ u, Complex.normSq ((isoM ⇑π * (K * isoM ⇑σ)) u 0) = ∑ u, Complex.normSq (K u 0) := by
  apply Complex.ofReal_injective
  rw [← C.trace_conj_single, ← C.trace_conj_single]
  have h1 : Matrix.single (0 : C.Q → F2) (0 : C.Q → F2) (1 : ℂ) * (isoM ⇑σ)ᴴ =
      Matrix.single 0 0 1 := by
    have h := congrArg conjTranspose (isoM_mul_single_zero σ)
    simpa [conjTranspose_mul] using h
  have hE : isoM ⇑σ * Matrix.single (0 : C.Q → F2) (0 : C.Q → F2) (1 : ℂ) * (isoM ⇑σ)ᴴ =
      Matrix.single 0 0 1 := by
    rw [isoM_mul_single_zero, h1]
  rw [show isoM ⇑π * (K * isoM ⇑σ) * Matrix.single 0 0 1 * (isoM ⇑π * (K * isoM ⇑σ))ᴴ =
      isoM ⇑π * (K * (isoM ⇑σ * Matrix.single 0 0 1 * (isoM ⇑σ)ᴴ) * Kᴴ) * (isoM ⇑π)ᴴ by
    simp only [conjTranspose_mul, Matrix.mul_assoc], hE,
    Matrix.trace_mul_comm (isoM ⇑π * (K * Matrix.single 0 0 1 * Kᴴ)), ← Matrix.mul_assoc,
    isoM_iso π.injective, Matrix.one_mul]

end Iso

/-! ### Kraus operators along permutations -/

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- Moving a location along two maps in turn. -/
theorem Op.map_eq_map_map {Q₁ Q₂ : Type} {f : Q → Q₁}
    {g : Q₁ → Q₂} {h : Q → Q₂} (hf : Function.Injective f) (hg : Function.Injective g)
    (hh : Function.Injective h) (e : ∀ q, h q = g (f q)) (op : Op Q) :
    op.map h hh = (op.map f hf).map g hg := by
  cases op <;> simp only [Op.map, e]

omit [Fintype Q] [DecidableEq Q] in
/-- A location moved along a map fixing its qubits is unchanged. -/
theorem Op.map_eq_self {f : Q → Q} (hf : Function.Injective f) {op : Op Q}
    (h : ∀ q ∈ op.supp, f q = q) : op.map f hf = op := by
  cases op <;> simp_all [Op.map, Op.supp]

omit [Fintype Q] in
/-- The `X` part of a fault of a location moved along an injective map. -/
theorem toF_faultX_map {B : Type} [DecidableEq B] {κ : Q → B} (hκ : Function.Injective κ)
    (op : Op Q) (f : Fault) : toF (faultX (op.map κ hκ) f) = ext κ (toF (faultX op f)) := by
  cases op <;> simp only [faultX, Op.map, toF_add, toF_single, ext_add hκ, ext_single hκ]

omit [Fintype Q] in
/-- The `Z` part of a fault of a location moved along an injective map. -/
theorem toF_faultZ_map {B : Type} [DecidableEq B] {κ : Q → B} (hκ : Function.Injective κ)
    (op : Op Q) (f : Fault) : toF (faultZ (op.map κ hκ) f) = ext κ (toF (faultZ op f)) := by
  cases op <;> simp only [faultZ, Op.map, toF_add, toF_single, ext_add hκ, ext_single hκ]

/-- **A location moved along an injective map acts on the moved register as the location.** -/
theorem kraus_map_mul_isoM {B : Type} [Fintype B] [DecidableEq B] {κ : Q → B}
    (hκ : Function.Injective κ) (β : Bool) (op : Op Q) (f : Fault) (b : Bool) :
    kraus β (op.map κ hκ) f b * isoM κ = isoM κ * kraus β op f b := by
  rw [kraus, kraus, toF_faultX_map hκ, toF_faultZ_map hκ, ← liftM_baseKraus hκ, Matrix.mul_assoc,
    liftM_mul_isoM hκ, ← Matrix.mul_assoc (pmat _ _) (isoM κ), QHam.pmat_ext_mul_isoM hκ,
    Matrix.mul_assoc]

/-- A location commutes with a permutation fixing its qubits. -/
theorem kraus_mul_isoM_of_fix (β : Bool) {op : Op Q} (f : Fault) (b : Bool) {e : Equiv.Perm Q}
    (he : ∀ q ∈ op.supp, e q = q) : kraus β op f b * isoM ⇑e = isoM ⇑e * kraus β op f b := by
  have h := kraus_map_mul_isoM e.injective β op f b
  rwa [Op.map_eq_self e.injective he] at h

omit [Fintype Q] [DecidableEq Q] in
/-- **An exchange of two qubits after a permutation is a permutation.** -/
theorem swap_mul_isoM {B : Type} [Fintype B] [DecidableEq B] {κ : Q → B}
    (hκ : Function.Injective κ) (a b : B) :
    Clifford.swap a b * isoM κ = isoM (Equiv.swap a b ∘ κ) := by
  by_cases h : a = b
  · rw [h, CSSTower.swap_self, Matrix.one_mul, Equiv.swap_self, Equiv.coe_refl,
      Function.id_comp]
  · have h1 := lift_swap_mul_isoM hκ (pairEmb h)
    rw [lift_swap] at h1
    exact h1

/-- Products of matrices multiplied on the left, from any start. -/
theorem foldl_mul_left {X α : Type} [Fintype X] [DecidableEq X] (N : α → Matrix X X ℂ)
    (P : List α) (A : Matrix X X ℂ) :
    P.foldl (fun M x => N x * M) A = P.foldl (fun M x => N x * M) 1 * A := by
  induction P generalizing A with
  | nil => simp
  | cons x P ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (N x * A), ih (N x * 1), Matrix.mul_one,
      Matrix.mul_assoc]

omit [Fintype Q] [DecidableEq Q] in
/-- A location does not change the record of another. -/
theorem qupd_apply_of_ne {L : Type} [DecidableEq L] {l l' : L} (h : l ≠ l') (op : Op Q)
    (c : Bool) (r : L → Bool) : qupd l' op c r l = r l := by
  cases op <;> simp [qupd, Function.update_of_ne h]

omit [Fintype Q] [DecidableEq Q] in
/-- The records of the locations `A` are not changed by later locations. -/
theorem qrec_append_apply {L : Type} [DecidableEq L] (β : L → Bool) (F : L → Fault)
    (A B : List (L × Op Q)) (m : L → Bool) {l : L} (hl : l ∉ B.map Prod.fst) :
    qrec β F (A ++ B) m l = qrec β F A m l := by
  induction B using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton B x ih =>
    rw [← List.append_assoc, qrec_snoc, qupd_apply_of_ne (fun e => hl (by simp [e])),
      ih fun h => hl (by simp [h])]

/-- The branch operator of a list of locations, the first location last. -/
theorem kprod_cons {L : Type} (β : L → Bool) (F : L → Fault) (x : L × Op Q)
    (P : List (L × Op Q)) (m : L → Bool) :
    kprod β F (x :: P) m = kprod β F P m * kraus (β x.1) x.2 (F x.1) (m x.1) := by
  exact (foldl_mul_left (fun x => kraus (β x.1) x.2 (F x.1) (m x.1)) P
    (kraus (β x.1) x.2 (F x.1) (m x.1) * 1)).trans (by rw [Matrix.mul_one]; rfl)

end Kraus

/-- **The split of a list with distinct labels at a label is unique.** -/
theorem eq_of_split_fst {α β : Type*} {L P P' R R' : List (α × β)} {x x' : α × β}
    (hL : (L.map Prod.fst).Nodup) (h : L = P ++ x :: R) (h' : L = P' ++ x' :: R')
    (hx : x.1 = x'.1) : P = P' ∧ x = x' ∧ R = R' := by
  have h1 := fst_notMem_of_split hL h
  refine (List.append_cons_inj_of_notMem ?_ ?_).mp (h.symm.trans h')
  · exact fun hm => h1.1 (hx ▸ List.mem_map_of_mem (f := Prod.fst) hm)
  · exact fun hm => h1.2 (hx ▸ List.mem_map_of_mem (f := Prod.fst) hm)

namespace SelectCircuit

variable {Out : Type} (D : SelectCircuit Out)

/-! ### Branches at fixed choices -/

variable (c : Choice D.Q D.L)

/-- **The Kraus operator of the branch `ω` with the switches of the fixed choices `c`**: the
product over the locations `P`, the first on the right. -/
noncomputable def rkprodC (F : D.L → Fault) (P : List (D.L × Op D.Q)) (ω : D.L → Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  P.foldl (fun M x => kraus (D.basis x.1) x.2 (F x.1) (ω x.1) * D.switchOp c x.1 * M) 1

/-- **The Kraus operator of the branch `ω` with the moves right after the choices**: after the
location `x` the qubits are permuted along the moves made there at the choices `c`. -/
noncomputable def vkprod (F : D.L → Fault) (P : List (D.L × Op D.Q)) (ω : D.L → Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  P.foldl (fun M x => isoM ⇑(renSwaps (D.movesAt c x)) *
    kraus (D.basis x.1) x.2 (F x.1) (ω x.1) * M) 1

/-- **The moves made but not yet switched** after the locations `P`, at the choices `c`: a move
stays until its slot qubit is used. -/
def pendOf (P : List (D.L × Op D.Q)) : List (D.Q × D.Q) :=
  P.foldl (fun ps x => ps.filter (fun p => p.1 ∉ x.2.supp) ++ D.movesAt c x) []

variable {D c}

theorem rkprodC_snoc (F : D.L → Fault) (P : List (D.L × Op D.Q)) (x : D.L × Op D.Q)
    (ω : D.L → Bool) : D.rkprodC c F (P ++ [x]) ω =
      kraus (D.basis x.1) x.2 (F x.1) (ω x.1) * D.switchOp c x.1 * D.rkprodC c F P ω := by
  unfold rkprodC
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem vkprod_snoc (F : D.L → Fault) (P : List (D.L × Op D.Q)) (x : D.L × Op D.Q)
    (ω : D.L → Bool) : D.vkprod c F (P ++ [x]) ω = isoM ⇑(renSwaps (D.movesAt c x)) *
      kraus (D.basis x.1) x.2 (F x.1) (ω x.1) * D.vkprod c F P ω := by
  unfold vkprod
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem vkprod_cons (F : D.L → Fault) (x : D.L × Op D.Q) (P : List (D.L × Op D.Q))
    (ω : D.L → Bool) : D.vkprod c F (x :: P) ω = D.vkprod c F P ω *
      (isoM ⇑(renSwaps (D.movesAt c x)) * kraus (D.basis x.1) x.2 (F x.1) (ω x.1)) := by
  unfold vkprod
  rw [List.foldl_cons, foldl_mul_left (fun x => isoM ⇑(renSwaps (D.movesAt c x)) *
    kraus (D.basis x.1) x.2 (F x.1) (ω x.1)), Matrix.mul_one]

theorem pendOf_snoc (P : List (D.L × Op D.Q)) (x : D.L × Op D.Q) :
    D.pendOf c (P ++ [x]) =
      (D.pendOf c P).filter (fun p => p.1 ∉ x.2.supp) ++ D.movesAt c x := by
  unfold pendOf
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The circuit at fixed choices and the moves after the choices**: the branch operator of the
renamed locations, followed by the renaming along all the moves, is the branch operator with the
moves right after the choices. -/
theorem kprod_fixAux_mul_isoM (F : D.L → Fault) (ω : D.L → Bool) (P : List (D.L × Op D.Q)) :
    kprod D.basis F (D.fixAux c P) ω * isoM ⇑(renSwaps (D.movesOf c P)) = D.vkprod c F P ω := by
  induction P with
  | nil => simp [fixAux, kprod, movesOf, vkprod, renSwaps, isoM_id]
  | cons x P ih =>
    have hρ : ∀ q, renSwaps (D.movesOf c (x :: P)) q =
        renSwaps (D.movesOf c P) (renSwaps (D.movesAt c x) q) := fun q => by
      rw [movesOf_cons, renSwaps_append, Equiv.trans_apply]
    simp only [fixAux, kprod_cons, vkprod_cons]
    rw [Op.map_eq_map_map (f := ⇑(renSwaps (D.movesAt c x)))
        (g := ⇑(renSwaps (D.movesOf c P))) (Equiv.injective _) (Equiv.injective _)
        (Equiv.injective _) hρ, Matrix.mul_assoc,
      isoM_comp_of_eq (Equiv.injective _) (Equiv.injective _) hρ,
      ← Matrix.mul_assoc (kraus _ _ _ _), kraus_map_mul_isoM, Matrix.mul_assoc,
      kraus_map_mul_isoM, ← Matrix.mul_assoc (kprod D.basis F (D.fixAux c P) ω), ih]

/-! ### The moves not yet switched -/

/-- **Where a pending move was made**: after a location of `P` with no use of its slot qubit
since. -/
theorem exists_of_mem_pendOf {P : List (D.L × Op D.Q)} {p : D.Q × D.Q}
    (hp : p ∈ D.pendOf c P) :
    ∃ A y B, P = A ++ y :: B ∧ p ∈ D.movesAt c y ∧ ∀ z ∈ B, p.1 ∉ z.2.supp := by
  induction P using List.reverseRecOn with
  | nil => exact absurd hp List.not_mem_nil
  | append_singleton P x ih =>
    rw [pendOf_snoc, List.mem_append, List.mem_filter] at hp
    rcases hp with ⟨hp, hx⟩ | hp
    · obtain ⟨A, y, B, rfl, hy, hB⟩ := ih hp
      refine ⟨A, y, B ++ [x], by simp, hy, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with hz | hz
      · exact hB z hz
      · rw [List.mem_singleton.mp hz]
        simpa using hx
    · exact ⟨P, x, [], rfl, hp, fun _ h => absurd h List.not_mem_nil⟩

/-- A move stays pending while its slot qubit is not used. -/
theorem mem_pendOf_of {A : List (D.L × Op D.Q)} {y : D.L × Op D.Q} {p : D.Q × D.Q}
    (hy : p ∈ D.movesAt c y) (B : List (D.L × Op D.Q)) (hB : ∀ z ∈ B, p.1 ∉ z.2.supp) :
    p ∈ D.pendOf c (A ++ y :: B) := by
  induction B using List.reverseRecOn with
  | nil =>
    rw [pendOf_snoc]
    exact List.mem_append_right _ hy
  | append_singleton B z ih =>
    rw [show A ++ y :: (B ++ [z]) = (A ++ y :: B) ++ [z] by simp, pendOf_snoc]
    refine List.mem_append_left _ (List.mem_filter.mpr
      ⟨ih fun z' hz' => hB z' (List.mem_append_left _ hz'), ?_⟩)
    simpa using hB z (by simp)

/-- **A location whose next use of a qubit is `x` comes before `x`**, and the qubit is not used in
between. -/
theorem exists_split_of_nextUse {P rest : List (D.L × Op D.Q)} {x y : D.L × Op D.Q} {q : D.Q}
    (h : D.prog = P ++ x :: rest) (hy : y ∈ D.prog)
    (hq : nextUse (skel D.prog) y.1 q = some x.1) :
    ∃ A B, P = A ++ y :: B ∧ (∀ z ∈ B, q ∉ z.2.supp) ∧ q ∈ x.2.supp := by
  obtain ⟨A, B', hA⟩ := List.append_of_mem hy
  replace hq := (nextUse_skel_of_split D.nodup hA q).symm.trans hq
  obtain ⟨B, op, R, rfl, hop, hB⟩ := exists_of_firstUse_skel hq
  have hA' : D.prog = (A ++ y :: B) ++ (x.1, op) :: R := by rw [hA]; simp
  obtain ⟨h1, h2, -⟩ := eq_of_split_fst D.nodup hA' h rfl
  refine ⟨A, B, h1.symm, hB, ?_⟩
  rw [← h2]
  exact hop

variable (c) in
/-- **The qubit of an attempt is not used before the switch of its slot qubit.** -/
theorem snd_notMem_of_switchFirst (hW : D.SwitchFirst) {A mid post : List (D.L × Op D.Q)}
    {y z : D.L × Op D.Q} {p : D.Q × D.Q} (h : D.prog = A ++ y :: (mid ++ z :: post))
    (hp : p ∈ D.movesAt c y) (hmid : ∀ z' ∈ mid, p.1 ∉ z'.2.supp) : p.2 ∉ z.2.supp := fun hz => by
  obtain ⟨g, hg, hpg⟩ := (mem_movesAt c).mp hp
  obtain ⟨z', hz', hpz⟩ := hW A y _ h g hg (c g) p hpg mid z post rfl hz
  exact hmid z' hz' hpz

variable (c) in
/-- The qubit of a pending move is not used by the next location. -/
theorem snd_notMem_of_mem_pendOf (hW : D.SwitchFirst) {P rest : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} {p : D.Q × D.Q} (h : D.prog = P ++ x :: rest) (hp : p ∈ D.pendOf c P) :
    p.2 ∉ x.2.supp := by
  obtain ⟨A, y, B, hP, hpy, hB⟩ := exists_of_mem_pendOf hp
  exact snd_notMem_of_switchFirst c hW (A := A) (mid := B) (post := rest)
    (by rw [h, hP]; simp) hpy hB

variable (c) in
/-- **A pending move is switched at the next use of its slot qubit**, a wait on it. -/
theorem switch_of_mem_pendOf (hS : D.IsSwitched) {P rest : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} {p : D.Q × D.Q} (h : D.prog = P ++ x :: rest) (hp : p ∈ D.pendOf c P)
    (hx : p.1 ∈ x.2.supp) : x.2 = .wait p.1 ∧ p ∈ D.movesInto c x.1 := by
  obtain ⟨A, y, B, hP, hpy, hB⟩ := exists_of_mem_pendOf hp
  have h' : D.prog = A ++ y :: (B ++ x :: rest) := by rw [h, hP]; simp
  have hy : y ∈ D.prog := by rw [h']; simp
  have hx' : x ∈ D.prog := by rw [h']; simp
  have hnext : nextUse (skel D.prog) y.1 p.1 = some x.1 :=
    (nextUse_skel_of_split D.nodup h' p.1).trans (firstUse_skel_append_cons hB hx)
  obtain ⟨g, hg, hpg⟩ := (mem_movesAt c).mp hpy
  obtain ⟨j, hj, hjw⟩ := (hS y hy g hg).2.2.2 p.1 (List.of_mem_zip hpg).1
  obtain rfl : x.1 = j := Option.some_inj.mp (hnext.symm.trans hj)
  refine ⟨congrArg Prod.snd (List.inj_on_of_nodup_map D.nodup hx' hjw rfl), ?_⟩
  exact List.mem_flatMap.mpr ⟨y, hy, List.mem_filter.mpr ⟨hpy, by simp [hnext]⟩⟩

variable (c) in
/-- **A move into a switch is pending there.** -/
theorem mem_pendOf_of_mem_movesInto {P rest : List (D.L × Op D.Q)} {x : D.L × Op D.Q}
    {p : D.Q × D.Q} (h : D.prog = P ++ x :: rest) (hp : p ∈ D.movesInto c x.1) :
    p ∈ D.pendOf c P ∧ p.1 ∈ x.2.supp := by
  obtain ⟨y, hy, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨hpy, hnext⟩ := List.mem_filter.mp hp
  obtain ⟨A, B, rfl, hB, hx⟩ := exists_split_of_nextUse h hy (of_decide_eq_true hnext)
  exact ⟨mem_pendOf_of hpy B hB, hx⟩

variable (c) in
/-- **The qubits of a pending move are in no choice made after a location not using the slot
qubit.** -/
theorem notMem_qubits_of_mem_pendOf (hG : D.ChoiceGap) (hW : D.SwitchFirst)
    {P rest : List (D.L × Op D.Q)} {x : D.L × Op D.Q} {p : D.Q × D.Q}
    (h : D.prog = P ++ x :: rest) (hp : p ∈ D.pendOf c P) (hx : p.1 ∉ x.2.supp) :
    ∀ g' ∈ D.sel x.1, p.1 ∉ g'.qubits ∧ p.2 ∉ g'.qubits := by
  obtain ⟨A, y, B, hP, hpy, hB⟩ := exists_of_mem_pendOf hp
  have h' : D.prog = A ++ y :: (B ++ x :: rest) := by rw [h, hP]; simp
  obtain ⟨g, hg, hpg⟩ := (mem_movesAt c).mp hpy
  have hq := Select.mem_qubits_of_mem_zip hpg
  have h1 : ∀ z ∈ B ++ [x], p.1 ∉ z.2.supp := fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hB z hz
    · rw [List.mem_singleton.mp hz]
      exact hx
  have h2 : ∀ z ∈ B ++ [x], p.2 ∉ z.2.supp := fun z hz => by
    obtain ⟨B1, B2, e⟩ := List.append_of_mem hz
    exact snd_notMem_of_switchFirst c hW (A := A) (mid := B1) (post := B2 ++ rest)
      (by rw [h', show B ++ x :: rest = (B ++ [x]) ++ rest by simp, e]; simp) hpy
      fun z' hz' => h1 z' (by rw [e]; simp [hz'])
  intro g' hg'
  exact ⟨(hG A y (B ++ x :: rest) h').2 g hg p.1 hq.1 B x rest rfl h1 g' hg',
    (hG A y (B ++ x :: rest) h').2 g hg p.2 hq.2 B x rest rfl h2 g' hg'⟩

/-- **The qubits of the pending moves are distinct.** -/
theorem nodup_pendOf (hS : D.IsSwitched) (hG : D.ChoiceGap) (hW : D.SwitchFirst)
    (P : List (D.L × Op D.Q)) : ∀ rest, D.prog = P ++ rest →
      ((D.pendOf c P).map Prod.fst ++ (D.pendOf c P).map Prod.snd).Nodup := by
  induction P using List.reverseRecOn with
  | nil => exact fun _ _ => List.nodup_nil
  | append_singleton P x ih =>
    intro rest h
    have h' : D.prog = P ++ x :: rest := by rw [h]; simp
    have hP := ih (x :: rest) h'
    rw [pendOf_snoc, (perm_pairs_append _ _).nodup_iff, List.nodup_append]
    have hsub := List.filter_sublist (p := fun p : D.Q × D.Q => decide (p.1 ∉ x.2.supp))
      (l := D.pendOf c P)
    refine ⟨((hsub.map Prod.fst).append (hsub.map Prod.snd)).nodup hP,
      nodup_movesAt c hS hG h', ?_⟩
    intro u hu v hv huv
    subst huv
    obtain ⟨p, hpf, hup⟩ : ∃ p ∈ (D.pendOf c P).filter (fun p => p.1 ∉ x.2.supp),
        u = p.1 ∨ u = p.2 := by
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        exact ⟨p, hp, Or.inl rfl⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        exact ⟨p, hp, Or.inr rfl⟩
    obtain ⟨g', hg', hvg⟩ : ∃ g' ∈ D.sel x.1, u ∈ g'.qubits := by
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨q, hq, e⟩ := List.mem_map.mp hv
        obtain ⟨g', hg', hqg⟩ := (mem_movesAt c).mp hq
        exact ⟨g', hg', e ▸ (Select.mem_qubits_of_mem_zip hqg).1⟩
      · obtain ⟨q, hq, e⟩ := List.mem_map.mp hv
        obtain ⟨g', hg', hqg⟩ := (mem_movesAt c).mp hq
        exact ⟨g', hg', e ▸ (Select.mem_qubits_of_mem_zip hqg).2⟩
    obtain ⟨hp, hpx⟩ := List.mem_filter.mp hpf
    have hn := notMem_qubits_of_mem_pendOf c hG hW h' hp (by simpa using hpx) g' hg'
    rcases hup with rfl | rfl
    · exact hn.1 hvg
    · exact hn.2 hvg

/-- **The switches and the pending moves**: the branch operator with the switches of the fixed
choices is the branch operator with the moves right after the choices, followed by undoing the
moves not yet switched. -/
theorem rkprodC_eq_isoM_mul_vkprod (hS : D.IsSwitched) (hG : D.ChoiceGap) (hW : D.SwitchFirst)
    (F : D.L → Fault) (ω : D.L → Bool) (P : List (D.L × Op D.Q)) : ∀ rest, D.prog = P ++ rest →
      D.rkprodC c F P ω = isoM ⇑(renSwaps (D.pendOf c P)) * D.vkprod c F P ω := by
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _
    simp [rkprodC, vkprod, pendOf, renSwaps, isoM_id]
  | append_singleton P x ih =>
    intro rest h
    have h' : D.prog = P ++ x :: rest := by rw [h]; simp
    have hnd := nodup_pendOf (c := c) hS hG hW P (x :: rest) h'
    have hnd' := nodup_pendOf (c := c) hS hG hW (P ++ [x]) rest h
    rw [pendOf_snoc] at hnd'
    have hπ : ∀ q, renSwaps (D.pendOf c (P ++ [x])) (renSwaps (D.movesAt c x) q) =
        renSwaps ((D.pendOf c P).filter fun p => p.1 ∉ x.2.supp) q := fun q => by
      rw [pendOf_snoc]
      exact renSwaps_append_renSwaps hnd' q
    suffices hsuff : ∃ e : Equiv.Perm D.Q,
        D.switchOp c x.1 * isoM ⇑(renSwaps (D.pendOf c P)) = isoM ⇑e ∧
          (∀ q ∈ x.2.supp, e q = q) ∧
            ∀ q, e q = renSwaps ((D.pendOf c P).filter fun p => p.1 ∉ x.2.supp) q by
      obtain ⟨e, he1, he2, he3⟩ := hsuff
      have hiso : isoM ⇑e = isoM ⇑(renSwaps (D.pendOf c (P ++ [x]))) *
          isoM ⇑(renSwaps (D.movesAt c x)) :=
        isoM_comp_of_eq (Equiv.injective _) (Equiv.injective _) fun q =>
          (he3 q).trans (hπ q).symm
      rw [rkprodC_snoc, vkprod_snoc, ih (x :: rest) h']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (D.switchOp c x.1), he1,
        ← Matrix.mul_assoc (kraus (D.basis x.1) x.2 (F x.1) (ω x.1)),
        kraus_mul_isoM_of_fix _ _ _ he2, Matrix.mul_assoc, hiso, Matrix.mul_assoc]
    rcases hh : (D.movesInto c x.1).head? with _ | p
    · have hnil : D.movesInto c x.1 = [] := List.head?_eq_none_iff.mp hh
      have hS1 : D.switchOp c x.1 = 1 := by simp [switchOp, hh]
      have hnot : ∀ p ∈ D.pendOf c P, p.1 ∉ x.2.supp := fun p hp hx => by
        have := (switch_of_mem_pendOf c hS h' hp hx).2
        rw [hnil] at this
        exact List.not_mem_nil this
      refine ⟨renSwaps (D.pendOf c P), by rw [hS1, Matrix.one_mul], fun q hq => ?_, fun q => ?_⟩
      · refine renSwaps_of_notMem (fun h1 => ?_) (fun h2 => ?_)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
          exact hnot p hp hq
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
          exact snd_notMem_of_mem_pendOf c hW h' hp hq
      · rw [List.filter_eq_self.mpr fun p hp => by simpa using hnot p hp]
    · obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hh
      have hpm : p ∈ D.movesInto c x.1 := by
        rw [htl]
        exact List.mem_cons_self
      have hS1 : D.switchOp c x.1 = Clifford.swap p.1 p.2 := by simp [switchOp, hh]
      obtain ⟨hpP, hpx⟩ := mem_pendOf_of_mem_movesInto c h' hpm
      have hwait := (switch_of_mem_pendOf c hS h' hpP hpx).1
      refine ⟨(renSwaps (D.pendOf c P)).trans (Equiv.swap p.1 p.2), ?_, fun q hq => ?_,
        fun q => ?_⟩
      · rw [hS1, swap_mul_isoM (Equiv.injective _), Equiv.coe_trans]
      · rw [hwait] at hq
        rw [List.mem_singleton.mp hq, Equiv.trans_apply, renSwaps_fst hnd hpP,
          Equiv.swap_apply_right]
      · rw [Equiv.trans_apply]
        refine (renSwaps_filter hnd hpP _ (fun p' _ => ?_) q).symm
        simp [hwait, Op.supp]

/-- **The branch with the switches of fixed choices has the Born probability of the branch of the
circuit at these choices.** -/
theorem sum_normSq_rkprodC (hS : D.IsSwitched) (hG : D.ChoiceGap) (hW : D.SwitchFirst)
    (F : D.L → Fault) (ω : D.L → Bool) :
    ∑ u, Complex.normSq (D.rkprodC c F D.prog ω u 0) = (D.fix c).branchProb F ω := by
  rw [rkprodC_eq_isoM_mul_vkprod hS hG hW F ω D.prog [] (by simp), ← kprod_fixAux_mul_isoM,
    sum_normSq_isoM_mul D.toCircuit]
  rfl

/-! ### The choices of a branch -/

/-- The moves into a location depend on the choices made before it only. -/
theorem movesInto_congr {c' : Choice D.Q D.L} {P rest : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (h : D.prog = P ++ x :: rest)
    (hc : ∀ y ∈ P, ∀ g ∈ D.sel y.1, c g = c' g) : D.movesInto c x.1 = D.movesInto c' x.1 := by
  unfold movesInto
  refine List.flatMap_congr fun y hy => ?_
  by_cases hyP : y ∈ P
  · have hm : D.movesAt c y = D.movesAt c' y := by
      unfold movesAt
      exact List.flatMap_congr fun g hg => by rw [hc y hyP g hg]
    rw [hm]
  · have h1 : ∀ c₀ : Choice D.Q D.L, (D.movesAt c₀ y).filter
        (fun p => nextUse (skel D.prog) y.1 p.1 = some x.1) = [] := fun c₀ =>
      List.filter_eq_nil_iff.mpr fun p _ hp => hyP (by
        obtain ⟨A, B, hP, -, -⟩ := exists_split_of_nextUse h hy (of_decide_eq_true hp)
        rw [hP]
        simp)
    rw [h1, h1]

/-- The exchange at a location depends on the choices made before it only. -/
theorem switchOp_congr {c' : Choice D.Q D.L} {P rest : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (h : D.prog = P ++ x :: rest)
    (hc : ∀ y ∈ P, ∀ g ∈ D.sel y.1, c g = c' g) : D.switchOp c x.1 = D.switchOp c' x.1 := by
  unfold switchOp
  rw [movesInto_congr h hc]

/-- **A branch switches at the choices made on its record**, when the checks of every choice are
recorded before it. -/
theorem rkprod_eq_rkprodC (hC : D.ChecksBefore) (F : D.L → Fault) (ω : D.L → Bool) :
    D.rkprod F D.prog ω = D.rkprodC (D.choicesOn (qrec D.basis F D.prog ω)) F D.prog ω := by
  suffices h : ∀ P rest, D.prog = P ++ rest → D.rkprod F P ω =
      D.rkprodC (D.choicesOn (qrec D.basis F D.prog ω)) F P ω from h _ [] (by simp)
  intro P
  induction P using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton P x ih =>
    intro rest h
    have h' : D.prog = P ++ x :: rest := by rw [h]; simp
    have hc : ∀ y ∈ P, ∀ g ∈ D.sel y.1, D.choicesOn (qrec D.basis F P ω) g =
        D.choicesOn (qrec D.basis F D.prog ω) g := by
      intro y hy g hg
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
      refine g.choice_congr fun l hl => ?_
      have hlA := hC A y (B ++ x :: rest) (by rw [h']; simp) g hg l hl
      have hlP : l ∈ (A ++ y :: B).map Prod.fst := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hlA ⊢
        tauto
      have hnd := D.nodup
      rw [h', List.map_append, List.nodup_append] at hnd
      have hl' : l ∉ (x :: rest).map Prod.fst := fun hm => hnd.2.2 l hlP l hm rfl
      rw [h', qrec_append_apply _ _ _ _ _ hl']
    rw [rkprod_snoc, rkprodC_snoc, ih _ h', switchOp_congr h' hc]

/-- **A branch of the circuit with classical control has the Born probability of the branch of
the circuit at the choices made on its record**, when the checks of every choice are recorded
before it and every switch comes before the later uses of the attempts. -/
theorem routedProb_eq_branchProb (hS : D.IsSwitched) (hC : D.ChecksBefore) (hG : D.ChoiceGap)
    (hW : D.SwitchFirst) (F : D.L → Fault) (ω : D.L → Bool) :
    D.routedProb F ω = (D.fix (D.choicesOn (qrec D.basis F D.prog ω))).branchProb F ω := by
  rw [routedProb, rkprod_eq_rkprodC hC, sum_normSq_rkprodC hS hG hW]

end SelectCircuit

end CSSTower
