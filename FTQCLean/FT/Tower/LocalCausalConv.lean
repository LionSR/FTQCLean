/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CausalTower
import FTQCLean.FT.Tower.MagicLocal

/-!
# The conversion to two lines with explicit, causal faults

Gottesman, Section 15.2.1: a circuit is made local by moving qubits with SWAP gates before each
two-qubit gate and back after it (`QLocal.conv`), and a Pauli fault anywhere in the block that
replaces a location acts as a Pauli fault of that location (`QLocal.frame_blockC`). For a whole
converted level of the tower with feed-forward, `MLocal.exists_convI_law` chooses the faults record
by record; nothing says that they are *causal* (`DistillTower.CausalG`), which the distillation of
magic states inside the tower needs (`FTQCLean.FT.Tower.DistillTower`). The faults
`QLocal.convG F'` are explicit, and the fault of a location reads only the faults of its block
(`QLocal.convG_congr`). This file proves them causal.

## Main statements

* `bornLawI_convC`: the Born rule of the converted circuit on the transported input with the
  faults `F'` is that of the circuit with the faults `convG F'` (`MLocal.bornLawI_conv` made
  explicit).
* `transport_embed`: a register input `σ` on the qubits `ι`, moved to the sites, is the input
  `σ` on the sites of the register, if the register qubits occupy their sites.
* `convJ`, `jgood_convJ`: a level of the tower with injection (`MInj.JLevel`) converted to the
  sites is again a good level (`MInj.JGood`: causal flags, sorted program, causal decoder,
  first waits `FirstOn` on the register sites, `PrepFirstH`, owner ranks), if the walks are
  safe, the locations act on occupants and the register qubits have sites of their own
  (`firstOn_progOf`).
* `convRefJ` (**the causal conversion**): the conversion of a level with causal faults
  (`DistillTower.cnoisy`) is a `LocationRefinement` of the level with causal faults: on every
  logical record the faults `convG (G κ)` reproduce the outcome distribution, are confined to
  the parents of the faulty converted locations, and are causal because a block is owned by the
  owner of its location.

## Restrictions

Pauli faults, the Clifford circuits of `STower` with the Steane code; the conversion of
`QLocal.conv` (walks on sites holding no qubit).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 14.4 and 15.2.1–15.2.3.
-/

open Finset Matrix STower CSSTower HTower ATower QLocal MTower

namespace DLocal

/-! ### The Born rule of the converted circuit with the explicit faults -/

section Prog

variable {P : Type} [Fintype P] [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

/-- **The Born rule of the converted circuit on the transported input, with explicit faults**:
with the faults `F'` it is the Born rule of `D` on its input with the faults `convG F'`
(`MLocal.bornLawI_conv` with the faults made explicit). -/
theorem bornLawI_convC [DecidableEq Out] (hs : SafeWalks σ path) (o₀ : P → Option D.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ D.prog) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (F' : (conv D σ path).L → Fault) :
    bornLawI (conv D σ path) (MLocal.transport σ o₀ ρ) F' =
      bornLawI D ρ (convG D σ path F') := by
  classical
  set G := convG D σ path F'
  set g : (Lab D σ path → Bool) → D.L → Bool := fun r' l => r' (mainLab D σ path l)
  set f : (Lab D σ path → Bool) → ℝ := recDistI (conv D σ path) (MLocal.transport σ o₀ ρ) F'
  let μ : (D.L → Bool) → ℝ := fun r => ∑ r' with g r' = r, f r'
  have hμ : μ = recDistI D ρ G := by
    refine eq_of_fhat_eq fun a => ?_
    have hfr' : g (STower.Circuit.frec (conv D σ path) F') = STower.Circuit.frec D G :=
      funext (frec_convC D σ path F' hs o₀ hocc)
    calc fhat μ a = ∑ r', f r' * chiR a (g r') := by
          unfold fhat
          simp only [μ, Finset.sum_mul]
          rw [← Finset.sum_fiberwise Finset.univ g fun r' => f r' * chiR a (g r')]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' hr' => ?_
          rw [(Finset.mem_filter.mp hr').2]
      _ = fhat f (extA D σ path a) := by
          unfold fhat
          simp only [chiR_extA, g]
      _ = chiR a (STower.Circuit.frec D G) * fhat (recDistI D ρ 0) a := by
          simp only [f]
          rw [recDistI_shift (conv D σ path) _ F', fhat_shift, chiR_extA,
            MLocal.fhat_recDistI_conv D σ path hs o₀ hWF hocc ρ]
          exact congrArg (fun r => chiR a r * _) hfr'
      _ = fhat (recDistI D ρ G) a := by
          rw [recDistI_shift D ρ G, fhat_shift]
  funext x
  rw [bornLawI_eq, bornLawI_eq, ← hμ]
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [μ]
  split_ifs with hx
  · refine Finset.sum_congr rfl fun r' hr' => ?_
    have : (conv D σ path).readout r' = x := by
      change D.readout (g r') = x
      rw [(Finset.mem_filter.mp hr').2, hx]
    exact ite_eq_left this
  · refine Finset.sum_eq_zero fun r' hr' => ?_
    have : (conv D σ path).readout r' ≠ x := by
      change D.readout (g r') ≠ x
      rw [(Finset.mem_filter.mp hr').2]
      exact hx
    simp [this]

theorem blkG_reflag {Out' : Type} (had ph : D.L → Bool) (ro : (D.L → Bool) → Out')
    (F' : (conv D σ path).L → Fault) :
    ∀ (x : D.L × Op D.Q) (hx : x ∈ (reflag D had ph ro).prog) (hx' : x ∈ D.prog),
      blkG (reflag D had ph ro) σ path F' x hx = blkG D σ path F' x hx'
  | (_, .prep _), _, _ => rfl
  | (_, .meas _), _, _ => rfl
  | (_, .wait _), _, _ => rfl
  | (_, .cnot _ _ _), _, _ => rfl

theorem convG_reflag {Out' : Type} (had ph : D.L → Bool) (ro : (D.L → Bool) → Out')
    (F' : (conv D σ path).L → Fault) :
    convG (reflag D had ph ro) σ path F' = convG D σ path F' :=
  funext fun l => blkG_reflag D σ path had ph ro F' (entry D l) (entry_mem D l) (entry_mem D l)

end Prog

/-! ### The register on its sites -/

section Embed

variable {R Q P : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Fintype P]
  [DecidableEq P] {st : Q → P} {o : P → Option Q} {ι : R → Q}

omit [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] in
theorem pushF_ext (hWF : WF st o) (hι : Function.Injective (st ∘ ι))
    (hocc : ∀ r, o (st (ι r)) = some (ι r)) (t : R → F2) :
    MLocal.pushF o (MInj.ext ι t) = MInj.ext (st ∘ ι) t := by
  have hι' : Function.Injective ι := hι.of_comp
  funext p
  unfold MLocal.pushF
  rcases h : o p with _ | q
  · refine (MInj.ext_off t fun ⟨r, hr⟩ => ?_).symm
    have := hocc r
    rw [Function.comp_apply] at hr
    rw [hr, h] at this
    cases this
  · have hp : st q = p := hWF p q h
    simp only [Option.elim_some]
    by_cases hq : q ∈ Set.range ι
    · obtain ⟨r, rfl⟩ := hq
      rw [← hp]
      have e1 := congrFun (MInj.ext_comp hι' t) r
      have e2 := congrFun (MInj.ext_comp hι t) r
      simp only [Function.comp_apply] at e1 e2
      rw [e1, e2]
    · rw [MInj.ext_off t hq]
      refine (MInj.ext_off t fun ⟨r, hr⟩ => hq ⟨r, ?_⟩).symm
      have := hocc r
      rw [Function.comp_apply] at hr
      rw [hr, h] at this
      exact (Option.some_injective _ this).symm

omit [Fintype R] [DecidableEq R] [DecidableEq P] in
theorem tKraus_mul_isoM (hWF : WF st o) (hι : Function.Injective (st ∘ ι))
    (hocc : ∀ r, o (st (ι r)) = some (ι r)) (y : {q // ¬ MLocal.Occ st o q} → F2) :
    MLocal.tKraus st o y * MInj.isoM ι = if y = 0 then MInj.isoM (st ∘ ι) else 0 := by
  have hoff : ∀ (t : R → F2) (q : {q // ¬ MLocal.Occ st o q}), MInj.ext ι t q = 0 := by
    intro t q
    refine MInj.ext_off t fun ⟨r, hr⟩ => q.property ?_
    rw [← hr]
    exact hocc r
  ext s t
  rw [Matrix.mul_apply, Finset.sum_eq_single (MInj.ext ι t)]
  · simp only [MLocal.tKraus, MInj.isoM, Matrix.of_apply, ite_true, mul_one]
    rw [pushF_ext hWF hι hocc]
    by_cases hy : y = 0
    · subst hy
      simp [hoff]
      rfl
    · have hc : ¬ ∀ q : {q // ¬ MLocal.Occ st o q}, MInj.ext ι t q = y q := fun h =>
        hy (funext fun q => (h q).symm.trans (hoff t q))
      have h1 : (if y = 0 then MInj.isoM (st ∘ ι) else (0 : Matrix (P → F2) (R → F2) ℂ)) = 0 := by
        simp [hy]
      rw [h1, Matrix.zero_apply]
      exact ite_eq_right_iff.mpr fun h => absurd h hc
  · intro u _ hu
    simp [MInj.isoM, hu]
  · simp

omit [DecidableEq P] in
/-- **The register moved to its sites**: the transport of the input `σ` of the register on the
qubits `ι` (the other qubits in `|0⟩`) is the input `σ` on the sites of the register, if the
register qubits occupy their (distinct) sites. -/
theorem transport_embed (hWF : WF st o) (hι : Function.Injective (st ∘ ι))
    (hocc : ∀ r, o (st (ι r)) = some (ι r)) (σR : Matrix (R → F2) (R → F2) ℂ) :
    MLocal.transport st o (MInj.embed ι σR) = MInj.embed (st ∘ ι) σR := by
  have key : ∀ y, MLocal.tKraus st o y * MInj.embed ι σR * (MLocal.tKraus st o y)ᴴ =
      if y = 0 then MInj.embed (st ∘ ι) σR else 0 := by
    intro y
    have e : MLocal.tKraus st o y * MInj.embed ι σR * (MLocal.tKraus st o y)ᴴ =
        (MLocal.tKraus st o y * MInj.isoM ι) * σR * (MLocal.tKraus st o y * MInj.isoM ι)ᴴ := by
      rw [MInj.embed, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, tKraus_mul_isoM hWF hι hocc]
    split_ifs
    · rfl
    · simp
  unfold MLocal.transport
  simp only [key]
  rw [Finset.sum_ite_eq' Finset.univ (0 : {q // ¬ MLocal.Occ st o q} → F2)]
  simp

end Embed

/-! ### First locations on converted programs -/

section FirstConv

variable {P : Type} [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

/-- **The sites of the block of a location acting on occupants**: those of its qubits and of
its walk, which holds no qubit. -/
theorem supp_blockD (hs : SafeWalks σ path) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {o : P → Option D.Q} (hok : OpOK σ o x.2) {z : Lab D σ path × Op P}
    (hz : z ∈ blockD D σ path x hx) {p : P} (hp : p ∈ z.2.supp) :
    (∃ q ∈ x.2.supp, p = σ q) ∨ ∀ d, σ d ≠ p := by
  obtain ⟨l, op⟩ := x
  have hmZ : (z.1.val.2.1, z.2) ∈ blockOps σ path op := by
    rw [← map_flag_blockD D σ path (l, op) hx]
    exact List.mem_map_of_mem (f := fun z : Lab D σ path × Op P => (z.1.val.2.1, z.2)) hz
  cases op with
  | cnot a b hab =>
    obtain ⟨ha, hb⟩ := hok
    have hσ : σ a ≠ σ b := fun h => hab (Option.some_injective _ (ha.symm.trans (h ▸ hb)))
    rcases supp_cnotBlock hmZ hp with h | h | h
    · exact Or.inl ⟨a, by simp [Op.supp], h⟩
    · exact Or.inl ⟨b, by simp [Op.supp], h⟩
    · exact Or.inr fun d hd => (hs a b hσ).2 d (hd ▸ h)
  | prep q =>
    simp only [blockOps, List.mem_singleton, Prod.mk.injEq] at hmZ
    rw [hmZ.2] at hp
    simp only [Op.supp, List.mem_singleton] at hp
    exact Or.inl ⟨q, by simp [Op.supp], hp⟩
  | meas q =>
    simp only [blockOps, List.mem_singleton, Prod.mk.injEq] at hmZ
    rw [hmZ.2] at hp
    simp only [Op.supp, List.mem_singleton] at hp
    exact Or.inl ⟨q, by simp [Op.supp], hp⟩
  | wait q =>
    simp only [blockOps, List.mem_singleton, Prod.mk.injEq] at hmZ
    rw [hmZ.2] at hp
    simp only [Op.supp, List.mem_singleton] at hp
    exact Or.inl ⟨q, by simp [Op.supp], hp⟩

/-- **The first location on a qubit with a site of its own stays first on its site** after the
conversion. -/
theorem firstOn_progOf (hs : SafeWalks σ path) {q : D.Q} {s : D.L}
    (hq : ∀ q', σ q' = σ q → q' = q) :
    ∀ (R : List (D.L × Op D.Q)) (hR : ∀ x ∈ R, x ∈ D.prog) (o : P → Option D.Q),
      OccOK σ o R → MInj.FirstOn q s R →
        MInj.FirstOn (σ q) (mainLab D σ path s) (progOf D σ path R hR)
  | [], _, _, _, h => by
    obtain ⟨P1, P2, he, -⟩ := h
    simp at he
  | x :: R, hR, o, hok, h => by
    rw [progOf_cons]
    rcases h.cases with rfl | ⟨hx, h⟩
    · rw [blockD_single D σ path (fun _ _ _ e => by cases e)]
      exact MInj.FirstOn.head _ _ _
    · refine MInj.FirstOn.prepend (fun z hz hzq => ?_) (firstOn_progOf hs hq R _ _ hok.2 h)
      rcases supp_blockD D σ path hs _ hok.1 hz hzq with ⟨q', hq', he⟩ | h'
      · exact hx (hq q' he.symm ▸ hq')
      · exact h' q rfl

end FirstConv

/-! ### Converted levels of the tower with injection -/

section ConvJ

open MInj DistillTower

variable {Out : Type} {A : FCircuit Out} {R : Type} {P : Type} [Fintype P] [DecidableEq P]

/-- **A level of the tower with injection converted to the sites `P`** (the conversion
`QLocal.conv`, flags on the flagged locations, the register on the sites of its qubits, its
first locations the flagged locations of their blocks). -/
noncomputable def convJ (lv : JLevel A R) (st : lv.B.Q → P) (path : lv.B.Q → lv.B.Q → List P) :
    JLevel A R where
  B := conv lv.B st path
  hadK κ y := if y.val.2.1 then lv.hadK κ y.val.1 else false
  phK κ y := if y.val.2.1 then lv.phK κ y.val.1 else false
  roK κ r := lv.roK κ fun l => r (mainLab lv.B st path l)
  own y := lv.own y.val.1
  ι r := st (lv.ι r)
  wl r := mainLab lv.B st path (lv.wl r)

variable {lv : JLevel A R} {st : lv.B.Q → P} {path : lv.B.Q → lv.B.Q → List P}

/-- **A converted good level is good**, if the walks are safe, the locations act on occupants
and the register qubits have sites of their own. -/
theorem jgood_convJ (hg : JGood A lv) (hs : SafeWalks st path) {o : P → Option lv.B.Q}
    (hocc : OccOK st o lv.B.prog) (hreg : ∀ r q, st q = st (lv.ι r) → q = lv.ι r) :
    JGood A (convJ lv st path) where
  flags κ κ' s h := by
    obtain ⟨h1, h2⟩ := hg.flags κ κ' s.val.1 h
    refine ⟨?_, ?_⟩
    · change (if s.val.2.1 then lv.hadK κ s.val.1 else false) =
        (if s.val.2.1 then lv.hadK κ' s.val.1 else false)
      rw [h1]
    · change (if s.val.2.1 then lv.phK κ s.val.1 else false) =
        (if s.val.2.1 then lv.phK κ' s.val.1 else false)
      rw [h2]
  sorted := MLocal.pairwise_conv lv.B st path (fun l => A.rk (lv.own l)) hg.sorted
  ro κ κ' ρ ρ' i hκ hρ := hg.ro κ κ' _ _ i hκ fun t ht => hρ (mainLab lv.B st path t) ht
  inj r r' h := hg.inj (hreg r' (lv.ι r) h)
  pf κ := by
    have h := prepFirstH_progOf (reflag lv.B (lv.hadK κ) (lv.phK κ) (lv.roK κ)) st path hs
        lv.B.prog (fun _ h => h) (Set.range lv.ι) (Set.range fun r => st (lv.ι r))
        (fun q ⟨r, hr⟩ => ⟨r, by rw [← hr]⟩) (hg.pf κ)
    rw [ULocal.progOf_reflag] at h
    exact h
  first r := firstOn_progOf lv.B st path hs (fun q' h => hreg r q' h) lv.B.prog (fun _ h => h)
    o hocc (hg.first r)
  wlf κ r := hg.wlf κ r
  wlinj r r' h := hg.wlinj (mainLab_injective lv.B st path h)
  minr r t := hg.minr r t.val.1

variable [Fintype R] [DecidableEq R]

/-- **The Born rule of a converted level on a slice**: with the faults `F'` of the converted
level, that of the level with the explicit faults `convG F'` (`bornLawI_convC` with the register
moved to its sites, `transport_embed`). -/
theorem bornLawI_convJ (hg : JGood A lv) (hs : SafeWalks st path)
    {o : P → Option lv.B.Q} (hWF : WF st o) (hocc : OccOK st o lv.B.prog)
    (hreg : ∀ r q, st q = st (lv.ι r) → q = lv.ι r)
    (hoccR : ∀ r, o (st (lv.ι r)) = some (lv.ι r)) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ : A.C.L → Bool) (F' : (convJ lv st path).B.L → Fault) :
    bornLawI (((convJ lv st path).toI σ).slice κ) ((convJ lv st path).toI σ).inp F' =
      bornLawI ((lv.toI σ).slice κ) (lv.toI σ).inp (convG lv.B st path F') := by
  have e1 : ((convJ lv st path).toI σ).inp = MLocal.transport st o (lv.toI σ).inp :=
    (transport_embed hWF (jgood_convJ hg hs hocc hreg).inj hoccR σ).symm
  rw [e1]
  have h2 := bornLawI_convC ((lv.toI σ).slice κ) st path hs o hWF hocc (lv.toI σ).inp F'
  rw [show convG ((lv.toI σ).slice κ) st path F' = convG lv.B st path F' from
    convG_reflag lv.B st path _ _ _ F'] at h2
  refine Eq.trans ?_ h2
  exact MLocal.bornLawI_of_eq (MLocal.slice_convI (lv.toI σ) st path o κ).symm _ _ HEq.rfl _ _
    HEq.rfl

variable [Fintype Out] [DecidableEq Out]

/-- **The conversion of a level with causal faults as a location refinement**: a causal
realization of the converted level is, on every logical record, a causal realization of the
level whose faults (`convG`, explicit) are confined to the parents of the faulty converted
locations. The causality is kept because the fault of a location reads only the faults of its
block, all owned by the owner of the location. -/
noncomputable def convRefJ (hg : JGood A lv) (hs : SafeWalks st path)
    {o : P → Option lv.B.Q} (hWF : WF st o) (hocc : OccOK st o lv.B.prog)
    (hreg : ∀ r q, st q = st (lv.ι r) → q = lv.ι r)
    (hoccR : ∀ r, o (st (lv.ι r)) = some (lv.ι r)) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) :
    LocationRefinement (cnoisy (convJ lv st path) (jgood_convJ hg hs hocc hreg) hσ)
      (cnoisy lv hg hσ) where
  parent y := y.val.1
  sim {Φ} G := by
    have hlaw : (lv.toI σ).lawG (fun κ => convG lv.B st path (G.val κ)) =
        ((convJ lv st path).toI σ).lawG G.val := by
      funext x
      unfold ILevel.lawG
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [bornLawI_convJ hg hs hWF hocc hreg hoccR σ κ (G.val κ)]
    refine ⟨⟨fun κ => convG lv.B st path (G.val κ), fun κ l hl => ?_, fun κ κ' l h => ?_,
      hlaw ▸ G.property.2.2⟩, hlaw⟩
    · refine convG_eq_zero lv.B st path fun y hy => G.property.1 κ y fun hyΦ => hl ?_
      exact Finset.mem_image.mpr ⟨y, hyΦ, hy⟩
    · exact convG_congr lv.B st path fun y hy => G.property.2.1 κ κ' y fun i hi => h i (hy ▸ hi)

end ConvJ

end DLocal
