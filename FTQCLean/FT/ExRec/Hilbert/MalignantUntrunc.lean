/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.MalignantF

/-!
# The book's family of minimal malignant sets in Hilbert space

Gottesman's bound (14.42) sums over the minimal malignant sets of the exRec of a location, the
*untruncated* one. Procedure 14.1 truncates exRecs, and the proof of Theorem 14.6 passes from a
set malignant for a truncated exRec to the untruncated exRec by eq. (14.15): a fault-free EC
gadget followed by the ideal decoder is the ideal decoder. `FTQCLean.FT.ExRec.MalignantRefined`
shows that eq. (14.15) does not follow from the ECRP and the ECCP, and proves the book's form in
the Pauli-frame model under eq. (14.15) as a hypothesis. This file does the same in Hilbert space,
for arbitrary completely positive faults.

* `MBSim.HasIdealFaultFreeEC` (**eq. (14.15) in Hilbert space**): every link has an admissible
  fault-free EC map whose Kraus operators, followed by the \*-decoder, are the \*-decoder followed
  by operators on the syndrome register.
* `MBSim.MalignantF.untruncate`, `MBSim.Malignant.untruncate`: under eq. (14.15), a set malignant
  for a truncated exRec is malignant for the untruncated exRec.
* `MBSim.minMalF_eq_bookMinMalF`, `MBSim.minMal_eq_bookMinMal`: the family of minimal malignant
  sets used by the level reduction is the book's.
* `MBSim.exists_reduced_noise_bookMinMalF` (**Theorem 14.6 with the family of eq. (14.42) as
  printed, under eq. (14.15)**).
* `BareMB.bareSim_hasIdealFaultFreeEC`: the bare simulation satisfies eq. (14.15).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), eq. (14.15), Definition 14.7, Procedure 14.1, Theorem 14.6 (eq. (14.42)) and its
proof (eqs. (14.43)–(14.48)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace KFam

variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type*}

/-- **Composing along a concatenation of lists.** Every product of a Kraus operator of the
composition of the maps `f k` along `l₁` with one of their composition along `l₂` is a Kraus
operator of their composition along `l₁ ++ l₂`. -/
theorem exists_listComp_append_op (f : ι → KFam X) (l₁ l₂ : List ι) :
    ∀ (b₁ : (listComp (l₁.map f)).idx) (b₂ : (listComp (l₂.map f)).idx),
      ∃ a : (listComp ((l₁ ++ l₂).map f)).idx,
        (listComp ((l₁ ++ l₂).map f)).op a = (listComp (l₁.map f)).op b₁ *
          (listComp (l₂.map f)).op b₂ := by
  induction l₁ with
  | nil => exact fun _ b₂ => ⟨b₂, (Matrix.one_mul _).symm⟩
  | cons x l ih =>
    intro b₁ b₂
    obtain ⟨a, ha⟩ := ih b₁.1 b₂
    refine ⟨(a, b₁.2), ?_⟩
    change (f x).op b₁.2 * (listComp ((l ++ l₂).map f)).op a =
      (f x).op b₁.2 * (listComp (l.map f)).op b₁.1 * _
    rw [ha, Matrix.mul_assoc]

/-- **Composing maps with commuting Kraus operators in another order.** If the Kraus operators of
`f k` and `f k'` commute for distinct members `k, k'` of a list without repetition, every Kraus
operator of the composition of the maps along the list is a Kraus operator of their composition
along any permutation of the list. -/
theorem exists_listComp_perm_op (f : ι → KFam X) {l₁ l₂ : List ι} (hp : l₁.Perm l₂) :
    l₁.Nodup → (∀ k ∈ l₁, ∀ k' ∈ l₁, k ≠ k' →
      ∀ a b, (f k).op a * (f k').op b = (f k').op b * (f k).op a) →
    ∀ a : (listComp (l₁.map f)).idx, ∃ a' : (listComp (l₂.map f)).idx,
      (listComp (l₂.map f)).op a' = (listComp (l₁.map f)).op a := by
  induction hp with
  | nil => exact fun _ _ a => ⟨a, rfl⟩
  | cons x _ ih =>
    intro hn hc a
    obtain ⟨a', ha'⟩ := ih hn.of_cons (fun k hk k' hk' => hc k (List.mem_cons_of_mem _ hk) k'
      (List.mem_cons_of_mem _ hk')) a.1
    refine ⟨(a', a.2), ?_⟩
    change (f x).op a.2 * _ = (f x).op a.2 * _
    rw [ha']
  | swap x y l =>
    intro hn hc a
    have hyx : y ≠ x := fun h => (List.nodup_cons.1 hn).1 (h ▸ List.mem_cons_self)
    refine ⟨((a.1.1, a.2), a.1.2), ?_⟩
    change (f x).op a.1.2 * ((f y).op a.2 * _) = (f y).op a.2 * ((f x).op a.1.2 * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc y List.mem_cons_self x
      (List.mem_cons_of_mem _ List.mem_cons_self) hyx]
  | trans h₁₂ _ ih₁₂ ih₂₃ =>
    intro hn hc a
    obtain ⟨b, hb⟩ := ih₁₂ hn hc a
    obtain ⟨c, hc'⟩ := ih₂₃ (h₁₂.nodup_iff.1 hn)
      (fun k hk k' hk' => hc k (h₁₂.mem_iff.2 hk) k' (h₁₂.mem_iff.2 hk')) b
    exact ⟨c, hc'.trans hb⟩

/-- **Composing commuting maps along a disjoint union.** Let `u` be the disjoint union of the
finite sets `s` and `t`, and let the Kraus operators of `f k` and `f k'` commute for distinct
`k, k' ∈ u`. Every product of a Kraus operator of the composition of the maps along `s` with one
of their composition along `t` is a Kraus operator of their composition along `u`. -/
theorem exists_listComp_toList_op (f : ι → KFam X) {s t u : Finset ι} (hst : Disjoint s t)
    (hu : ∀ k, k ∈ u ↔ k ∈ s ∨ k ∈ t)
    (hc : ∀ k ∈ u, ∀ k' ∈ u, k ≠ k' →
      ∀ a b, (f k).op a * (f k').op b = (f k').op b * (f k).op a)
    (b₁ : (listComp (s.toList.map f)).idx) (b₂ : (listComp (t.toList.map f)).idx) :
    ∃ a : (listComp (u.toList.map f)).idx, (listComp (u.toList.map f)).op a =
      (listComp (s.toList.map f)).op b₁ * (listComp (t.toList.map f)).op b₂ := by
  obtain ⟨e, he⟩ := exists_listComp_append_op f s.toList t.toList b₁ b₂
  have hmem : ∀ k, k ∈ s.toList ++ t.toList ↔ k ∈ u.toList := fun k => by
    rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList, hu]
  have hn : (s.toList ++ t.toList).Nodup :=
    s.nodup_toList.append t.nodup_toList fun k hs ht =>
      Finset.disjoint_left.1 hst (Finset.mem_toList.1 hs) (Finset.mem_toList.1 ht)
  obtain ⟨a, ha⟩ := exists_listComp_perm_op f
    ((List.perm_ext_iff_of_nodup hn u.nodup_toList).2 hmem) hn
    (fun k hk k' hk' => hc k (Finset.mem_toList.1 ((hmem k).1 hk)) k'
      (Finset.mem_toList.1 ((hmem k').1 hk'))) e
  exact ⟨a, ha.trans he⟩

end KFam

end HilbertStrip

namespace HilbertMB

namespace MBSim

open HilbertStrip

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  (P : MBSim C Λ Xb R Le Lg)

/-- **Eq. (14.15) in Hilbert space**: the EC gadget of every link has an admissible fault-free
map each of whose Kraus operators `K` satisfies `D K = (1 ⊗ E) D` for the \*-decoder `D` and an
operator `E` on the syndrome register and the environments. A fault-free EC gadget followed by
the decoder is the decoder, on every input. -/
def HasIdealFaultFreeEC : Prop :=
  ∀ k : Lk, ∃ (K : KFam (∀ b, Xb b)) (E : K.idx → Matrix R R ℂ), P.admEC k ∅ K ∧
    ∀ a, P.dec * K.op a = ((1 : Matrix L L ℂ) ⊗ₖ E a) * P.dec

variable {P}

namespace Realization

variable {Φ Φ' : Finset (Site n Lk Le Lg)}

/-- **`r'` is `r` with ideal trailing EC gadgets on the cut output links of `j`**: the two
realizations have the same gadget of `j` and the same EC gadgets except on the output links of
`j` that are cut, where the EC maps of `r'` commute with the \*-decoder up to operators on the
syndrome register. -/
def IsFreeTrail (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) : Prop :=
  r'.gad j = r.gad j ∧ (∀ k, ¬ (Λ.W.prod k = j ∧ cut k = true) → r'.ec k = r.ec k) ∧
    ∀ k, Λ.W.prod k = j → cut k = true → ∃ E : (r'.ec k).idx → Matrix R R ℂ,
      ∀ a, P.dec * (r'.ec k).op a = ((1 : Matrix L L ℂ) ⊗ₖ E a) * P.dec

omit [Fintype Lk] in
/-- Under `IsFreeTrail`, the two realizations have the same EC gadgets on the input links of
`j`. -/
theorem IsFreeTrail.ec_eq_of_cons {r' : P.Realization Φ'} {r : P.Realization Φ}
    {j : Fin (n + 2)} {cut : Lk → Bool} (hft : r'.IsFreeTrail r j cut) {k : Lk}
    (hk : Λ.W.cons k = j) : r'.ec k = r.ec k :=
  hft.2.1 k fun h => (Λ.prod_lt_cons k).ne (by rw [h.1, hk])

omit [Fintype Lk] in
/-- **Completing a truncated exRec by fault-free trailing EC gadgets**: under eq. (14.15), every
realization `r` has a companion `r'` with ideal fault-free EC gadgets on the cut output links of
`j`, whose faults in the untruncated exRec of `j` are the faults of `r` in the truncated one. -/
theorem exists_freeTrail (h : P.HasIdealFaultFreeEC) (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) :
    ∃ (Φ' : Finset (Site n Lk Le Lg)) (r' : P.Realization Φ'),
      Λ.W.faultsIn Φ' j (fun _ => false) = Λ.W.faultsIn Φ j cut ∧ r'.IsFreeTrail r j cut := by
  classical
  choose K E hK hE using h
  let cutL : Lk → Prop := fun k => Λ.W.prod k = j ∧ cut k = true
  let Φ' : Finset (Site n Lk Le Lg) := Φ.filter fun x =>
    ∀ k a, x = DagExRec.Site.ec k a → ¬ cutL k
  have hec : ∀ k a, DagExRec.Site.ec k a ∈ Φ' ↔ DagExRec.Site.ec k a ∈ Φ ∧ ¬ cutL k :=
    fun k a => by
      simp only [Φ', mem_filter]
      refine and_congr_right fun _ => ⟨fun h => h k a rfl, fun h k' a' he => ?_⟩
      obtain ⟨rfl, rfl⟩ := DagExRec.Site.ec_injective2 he
      exact h
  have hgad : ∀ (j' : Fin (n + 2)) (a : Lg),
      DagExRec.Site.gad (Lg := fun _ => Lg) j' a ∈ Φ' ↔
        DagExRec.Site.gad (Lg := fun _ => Lg) j' a ∈ Φ := fun j' a => by
    simp only [Φ', mem_filter, and_iff_left_iff_imp]
    exact fun _ k b he => by simp [DagExRec.Site.ec, DagExRec.Site.gad] at he
  let ec : Lk → KFam (∀ b, Xb b) := fun k => if cutL k then K k else r.ec k
  have hecut : ∀ k, cutL k → ec k = K k := fun k hk => ite_eq_left hk
  have hecunc : ∀ k, ¬ cutL k → ec k = r.ec k := fun k hk => ite_eq_right hk
  refine ⟨Φ', ⟨ec, r.gad, fun k => ?_, fun j' => ?_⟩, ?_, rfl, hecunc, fun k hp hc => ?_⟩
  · by_cases hk : cutL k
    · have he : ecFaults Φ' k = ∅ := Finset.eq_empty_of_forall_notMem fun a ha =>
        ((hec k a).1 (mem_filter.1 ha).2).2 hk
      rw [hecut k hk, he]
      exact hK k
    · have he : ecFaults Φ' k = ecFaults Φ k := by
        ext a
        simp only [ecFaults, mem_filter, mem_univ, true_and, hec, hk, not_false_eq_true,
          and_true]
      rw [hecunc k hk, he]
      exact r.ec_adm k
  · have he : gadFaults Φ' j' = gadFaults Φ j' := by
      ext a
      simp only [gadFaults, mem_filter, mem_univ, true_and, hgad]
    rw [he]
    exact r.gad_adm j'
  · ext x
    rcases x with ⟨k, a⟩ | ⟨j', a⟩
    · change DagExRec.Site.ec k a ∈ Λ.W.faultsIn Φ' j _ ↔
        DagExRec.Site.ec k a ∈ Λ.W.faultsIn Φ j _
      simp only [DagExRec.Wiring.faultsIn, mem_filter, hec, DagExRec.Wiring.inExRec_ec]
      have hlt := Λ.prod_lt_cons k
      by_cases hcons : Λ.W.cons k = j
      · have : Λ.W.prod k ≠ j := fun h => by rw [h, hcons] at hlt; exact lt_irrefl _ hlt
        simp [cutL, hcons, this]
      · cases hck : cut k <;> simp [cutL, hcons, hck]
    · change DagExRec.Site.gad j' a ∈ Λ.W.faultsIn Φ' j _ ↔
        DagExRec.Site.gad j' a ∈ Λ.W.faultsIn Φ j _
      simp only [DagExRec.Wiring.faultsIn, mem_filter, hgad, DagExRec.Wiring.inExRec_gad]
  · change ∃ E : (ec k).idx → Matrix R R ℂ, ∀ a, P.dec * (ec k).op a = _
    rw [hecut k ⟨hp, hc⟩]
    exact ⟨E k, hE k⟩

/-- **The untruncated rectangle of `r'` contains the truncated rectangle of `r`**: a Kraus
operator of the composition of the EC gadgets of `r'` on the cut output links of `j`, times a
Kraus operator of the rectangle of `r` truncated by `cut`, is a Kraus operator of the untruncated
rectangle of `r'` (EC gadgets of distinct output links of `j` act on distinct blocks and
commute). -/
theorem IsFreeTrail.exists_rectK_op {r' : P.Realization Φ'} {r : P.Realization Φ}
    {j : Fin (n + 2)} {cut : Lk → Bool} (hft : r'.IsFreeTrail r j cut)
    (c : (r'.listK (univ.filter fun k => Λ.W.prod k = j ∧ cut k = true)).idx)
    (a : (r.rectK j cut).idx) :
    ∃ a' : (r'.rectK j fun _ => false).idx, (r'.rectK j fun _ => false).op a' =
      (r'.listK (univ.filter fun k => Λ.W.prod k = j ∧ cut k = true)).op c *
        (r.rectK j cut).op a := by
  obtain ⟨g, hg⟩ : ∃ g : (r'.gad j).idx, (r'.gad j).op g = (r.gad j).op a.1 := by
    have : ∀ g : (r.gad j).idx, ∃ g' : (r'.gad j).idx, (r'.gad j).op g' = (r.gad j).op g := by
      rw [hft.1]
      exact fun g => ⟨g, rfl⟩
    exact this a.1
  have hmap : (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false).toList.map r.ec =
      (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false).toList.map r'.ec :=
    List.map_congr_left fun k hk => (hft.2.1 k fun h => by
      have := (mem_filter.1 (mem_toList.1 hk)).2.2
      rw [h.2] at this
      exact Bool.noConfusion this).symm
  obtain ⟨b, hb⟩ : ∃ b : (KFam.listComp ((univ.filter fun k =>
      Λ.W.prod k = j ∧ cut k = false).toList.map r'.ec)).idx,
      (KFam.listComp ((univ.filter fun k => Λ.W.prod k = j ∧ cut k = false).toList.map
        r'.ec)).op b = (r.listK (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false)).op a.2 := by
    unfold listK
    rw [← hmap]
    exact ⟨a.2, rfl⟩
  obtain ⟨e, he⟩ := KFam.exists_listComp_toList_op r'.ec
    (u := univ.filter fun k => Λ.W.prod k = j ∧ (fun _ => false) k = false)
    (Finset.disjoint_filter.2 fun k _ h h' => by rw [h.2] at h'; exact Bool.noConfusion h'.2)
    (fun k => by cases hk : cut k <;> simp [hk])
    (fun k hk k' hk' hne a b => (r'.ec_supp k a).commute_of_disjoint (r'.ec_supp k' b)
      (Finset.disjoint_singleton.2 fun hb => hne (Λ.lblk_inj k k'
        (((mem_filter.1 hk).2.1).trans ((mem_filter.1 hk').2.1).symm) hb))) c b
  refine ⟨(g, e), ?_⟩
  change (KFam.listComp _).op e * (r'.gad j).op g =
    (r'.listK _).op c * ((r.listK _).op a.2 * (r.gad j).op a.1)
  rw [he, hb, hg, Matrix.mul_assoc]
  rfl

/-- **A correct untruncated rectangle with ideal trailing EC gadgets is correct truncated.** If
every Kraus operator of the untruncated rectangle of `r'`, in decoded coordinates and on the
inputs filtered by `M₀`, acts as `G` on the logical register, so does every Kraus operator of the
rectangle of `r` truncated by `cut`. -/
theorem IsFreeTrail.decoded_rect {r' : P.Realization Φ'} {r : P.Realization Φ}
    {j : Fin (n + 2)} {cut : Lk → Bool} (hft : r'.IsFreeTrail r j cut)
    (M₀ : Matrix (L × R) (L × R) ℂ) (G : Matrix L L ℂ)
    (h : ∀ a', ∃ A' : Matrix R R ℂ,
      P.dec * (r'.rectK j fun _ => false).op a' * P.decᴴ * M₀ = G ⊗ₖ A') :
    ∀ a, ∃ A : Matrix R R ℂ, P.dec * (r.rectK j cut).op a * P.decᴴ * M₀ = G ⊗ₖ A := by
  intro a
  set W := r'.listK (univ.filter fun k => Λ.W.prod k = j ∧ cut k = true)
  have hE : ∀ c, ∃ E : Matrix R R ℂ, P.dec * W.op c = ((1 : Matrix L L ℂ) ⊗ₖ E) * P.dec :=
    KFam.listComp_op_induction
      (fun A => ∃ E : Matrix R R ℂ, P.dec * A = ((1 : Matrix L L ℂ) ⊗ₖ E) * P.dec)
      ⟨1, by rw [one_kronecker_one, Matrix.mul_one, Matrix.one_mul]⟩
      (fun A B ⟨E, hA⟩ ⟨F, hB⟩ => ⟨E * F, by
        rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc,
          ← mul_kronecker_mul, Matrix.one_mul]⟩)
      fun F hF => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hF
        obtain ⟨hkj, hkc⟩ := (mem_filter.1 (mem_toList.1 hk)).2
        obtain ⟨E, hE⟩ := hft.2.2 k hkj hkc
        exact fun b => ⟨E b, hE b⟩
  choose E hE using hE
  have hfac : ∀ c, ∃ a' : (r'.rectK j fun _ => false).idx,
      (r'.rectK j fun _ => false).op a' = W.op c * (r.rectK j cut).op a :=
    fun c => hft.exists_rectK_op c a
  choose a' ha' using hfac
  choose A' hA' using h
  refine ⟨∑ c, (E c)ᴴ * A' (a' c), ?_⟩
  have hEc : ∀ c, ((1 : Matrix L L ℂ) ⊗ₖ E c) = P.dec * W.op c * P.decᴴ := fun c => by
    rw [hE c, Matrix.mul_assoc, P.dec_unitary, Matrix.mul_one]
  have hsum : ∑ c, ((1 : Matrix L L ℂ) ⊗ₖ E c)ᴴ * ((1 : Matrix L L ℂ) ⊗ₖ E c) = 1 := by
    have hTP : ∑ c, (W.op c)ᴴ * W.op c = 1 := r'.isTP_listK _
    calc ∑ c, ((1 : Matrix L L ℂ) ⊗ₖ E c)ᴴ * ((1 : Matrix L L ℂ) ⊗ₖ E c)
        = ∑ c, P.dec * ((W.op c)ᴴ * W.op c) * P.decᴴ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hEc c]
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P.decᴴ P.dec, P.dec_isometry, Matrix.one_mul]
      _ = 1 := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, hTP, Matrix.mul_one, P.dec_unitary]
  have hstep : ∀ c, ((1 : Matrix L L ℂ) ⊗ₖ E c) * (P.dec * (r.rectK j cut).op a * P.decᴴ * M₀) =
      G ⊗ₖ A' (a' c) := fun c => by
    rw [← hA' (a' c), ha' c, ← Matrix.mul_assoc P.dec, hE c]
    simp only [Matrix.mul_assoc]
  calc P.dec * (r.rectK j cut).op a * P.decᴴ * M₀
      = (∑ c, ((1 : Matrix L L ℂ) ⊗ₖ E c)ᴴ * ((1 : Matrix L L ℂ) ⊗ₖ E c)) *
        (P.dec * (r.rectK j cut).op a * P.decᴴ * M₀) := by rw [hsum, Matrix.one_mul]
    _ = ∑ c, ((1 : Matrix L L ℂ) ⊗ₖ E c)ᴴ * (G ⊗ₖ A' (a' c)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_assoc, hstep c]
    _ = ∑ c, G ⊗ₖ ((E c)ᴴ * A' (a' c)) := by
      simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    _ = G ⊗ₖ ∑ c, (E c)ᴴ * A' (a' c) := (map_sum (kroneckerBilinear (R := ℂ) G) _ _).symm

/-- Under the relation `IsFreeTrail`, correctness of the untruncated exRec of `r'` gives
correctness of the truncated exRec of `r` (per-block preparation). -/
theorem IsFreeTrail.correctAtF {r' : P.Realization Φ'} {r : P.Realization Φ}
    {j : Fin (n + 2)} {cut : Lk → Bool} (hft : r'.IsFreeTrail r j cut)
    (h : r'.CorrectAtF j fun _ => false) : r.CorrectAtF j cut := by
  obtain ⟨g⟩ := h
  choose A hA using hft.decoded_rect (g.Pi ⊗ₖ g.Pf) (C.gate j * g.Pi) fun a' =>
    ⟨g.A a', g.rect a'⟩
  exact ⟨⟨g.Pi, g.Pf, g.Q, g.Qi, A, g.Pi_herm, g.Pi_idem, g.Pi_ne, g.Pf_herm, g.Pf_idem,
    fun k hk => by rw [← hft.ec_eq_of_cons hk]; exact g.lead k hk, g.fresh, g.filt, hA⟩⟩

/-- Under the relation `IsFreeTrail`, correctness of the untruncated exRec of `r'` gives
correctness of the truncated exRec of `r` (blocks prepared at the first location). -/
theorem IsFreeTrail.correctAt {r' : P.Realization Φ'} {r : P.Realization Φ}
    {j : Fin (n + 2)} {cut : Lk → Bool} (hft : r'.IsFreeTrail r j cut)
    (h : r'.CorrectAt j fun _ => false) : r.CorrectAt j cut := by
  obtain ⟨Pf, Q, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨Pf, Q, h1, h2, h3, fun k hk => ?_, h5,
    hft.decoded_rect (StripSim.inProj C j ⊗ₖ Pf) (C.gate j * StripSim.inProj C j) h6⟩
  rw [← hft.ec_eq_of_cons hk]
  exact h4 k hk

end Realization

/-! ### Truncated malignant sets are malignant for the untruncated exRec -/

/-- **Under eq. (14.15), a set malignant for a truncated exRec is malignant for the untruncated
exRec** (the step of the proof of Theorem 14.6 that lets eq. (14.42) sum over the malignant sets
of the exRec), per-block preparation. -/
theorem MalignantF.untruncate (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (hS : P.MalignantF j cut S) :
    P.MalignantF j (fun _ => false) S := by
  obtain ⟨Φ, r, rfl, hc⟩ := hS
  obtain ⟨Φ', r', hΦ', hft⟩ := r.exists_freeTrail h j cut
  exact ⟨Φ', r', hΦ', fun hc' => hc (hft.correctAtF hc')⟩

/-- **Under eq. (14.15), a set malignant for a truncated exRec is malignant for the untruncated
exRec** (blocks prepared at the first location). -/
theorem Malignant.untruncate (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (hS : P.Malignant j cut S) :
    P.Malignant j (fun _ => false) S := by
  obtain ⟨Φ, r, rfl, hc⟩ := hS
  obtain ⟨Φ', r', hΦ', hft⟩ := r.exists_freeTrail h j cut
  exact ⟨Φ', r', hΦ', fun hc' => hc (hft.correctAt hc')⟩

theorem anyMalF_iff (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)}
    {S : Finset (Site n Lk Le Lg)} : P.AnyMalF j S ↔ P.MalignantF j (fun _ => false) S :=
  ⟨fun ⟨_, hc⟩ => hc.untruncate h, fun hc => ⟨_, hc⟩⟩

theorem anyMal_iff (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)}
    {S : Finset (Site n Lk Le Lg)} : P.AnyMal j S ↔ P.Malignant j (fun _ => false) S :=
  ⟨fun ⟨_, hc⟩ => hc.untruncate h, fun hc => ⟨_, hc⟩⟩

variable (P)

open scoped Classical in
/-- **The book's minimal malignant sets** of the location `j` (Gottesman, eq. (14.42)), per-block
preparation: the minimal sets of locations malignant for the untruncated exRec of `j`. -/
noncomputable def bookMinMalF (j : Fin (n + 2)) : Finset (Finset (Site n Lk Le Lg)) :=
  (Λ.W.exRec j fun _ => false).powerset.filter fun M =>
    P.MalignantF j (fun _ => false) M ∧ ∀ M' ⊂ M, ¬ P.MalignantF j (fun _ => false) M'

open scoped Classical in
/-- **The book's minimal malignant sets** of the location `j` (Gottesman, eq. (14.42)), blocks
prepared at the first location. -/
noncomputable def bookMinMal (j : Fin (n + 2)) : Finset (Finset (Site n Lk Le Lg)) :=
  (Λ.W.exRec j fun _ => false).powerset.filter fun M =>
    P.Malignant j (fun _ => false) M ∧ ∀ M' ⊂ M, ¬ P.Malignant j (fun _ => false) M'

variable {P}

/-- **The family of the level reduction is the book's under eq. (14.15)** (per-block
preparation). -/
theorem minMalF_eq_bookMinMalF (h : P.HasIdealFaultFreeEC) (j : Fin (n + 2)) :
    P.minMalF j = P.bookMinMalF j := by
  classical
  unfold minMalF bookMinMalF
  refine filter_congr fun M _ => ?_
  simp only [anyMalF_iff h]

/-- **The family of the level reduction is the book's under eq. (14.15)** (blocks prepared at
the first location). -/
theorem minMal_eq_bookMinMal (h : P.HasIdealFaultFreeEC) (j : Fin (n + 2)) :
    P.minMal j = P.bookMinMal j := by
  classical
  unfold minMal bookMinMal
  refine filter_congr fun M _ => ?_
  simp only [anyMal_iff h]

/-- **Theorem 14.6 with the family of eq. (14.42) as printed, under eq. (14.15)** (Gottesman,
p. 267): if the exRecs with at most `t` faults are correct and a fault-free EC gadget followed by
the \*-decoder is the \*-decoder, every adversarial local stochastic noise `ν` on `FT(C)` is
simulated, with the same outcome distribution, by an adversarial local stochastic noise on `C`
whose rate at `j` is the sum over the minimal malignant sets `M` of the untruncated exRec of `j`
of `∏_{l ∈ M} p_l`. -/
theorem exists_reduced_noise_bookMinMalF [Fintype Out] [DecidableEq Out] {t : ℕ}
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (h : P.HasIdealFaultFreeEC) {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftNoisyF _ hP not_countBad_empty) I) :
    ∃ ν' : AdvNoise (C.noisy R) I, ν'.out = ν.out ∧
      (∀ j, ν'.rate j = ∑ M ∈ P.bookMinMalF j, ∏ l ∈ M, ν.rate l) ∧
      ∀ j, ∀ M ∈ P.bookMinMalF j, t + 1 ≤ M.card ∧ M ⊆ (Λ.W.exRec j fun _ => false) := by
  obtain ⟨ν', h1, h2, h3⟩ := exists_reduced_noise_minMalF hP ν
  exact ⟨ν', h1, fun j => by rw [h2, minMalF_eq_bookMinMalF h],
    fun j M hM => h3 j M (by rwa [minMalF_eq_bookMinMalF h])⟩

end MBSim

/-! ### Non-vacuity: the bare simulation -/

namespace BareMB

open HilbertStrip

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B] {Lb : B → Type} [∀ b, Fintype (Lb b)]
  [∀ b, DecidableEq (Lb b)] {Out : Type} (C : StripCircuit n (∀ b, Lb b) Out) {Lk : Type}
  (Λ : Layout n B Lk) (Le Lg : Type)

/-- **The bare simulation satisfies eq. (14.15)**: its fault-free wait locations are the
identity. -/
theorem bareSim_hasIdealFaultFreeEC : (bareSim C Λ Le Lg).HasIdealFaultFreeEC := fun k =>
  ⟨⟨Unit, fun _ => 1⟩, fun _ => 1,
    ⟨by
      change ∑ _a : Unit, (1 : Matrix (∀ b, Lb b) (∀ b, Lb b) ℂ)ᴴ * 1 = 1
      simp,
    fun _ => Matrix.isSupportedOn_one _, fun _ _ => ⟨1, (one_smul _ _).symm⟩⟩,
    fun _ => by
      change bareDec * 1 = ((1 : Matrix (∀ b, Lb b) (∀ b, Lb b) ℂ) ⊗ₖ 1) * bareDec
      rw [one_kronecker_one, Matrix.mul_one, Matrix.one_mul]⟩

end BareMB

end HilbertMB
