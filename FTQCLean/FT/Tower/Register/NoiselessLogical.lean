/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.NoiselessEncoder
import FTQCLean.FT.Tower.Register.Compile
import FTQCLean.FT.Tower.Gadgets.Noiseless.Support

/-!
# Logical register gadgets and the step of a rectangle

`RGadgets.IsLogical` is the register form of `Gadgets.IsLogical`: properties of the fixed
fragments of one level of encoding into blocks carrying the logical qubits `μ`, each an identity
of matrices on the qubits of one fragment. The encoder `enc f` of a block with Pauli frame `f` is
an isometry from the `μ` logical qubits to the block (`P_f V` for the encoding isometry `V` of a
stabilizer code with `μ` logical qubits). Every gadget acts on the logical qubits of its blocks
uniformly: a gate of kind `k` acts as `k` on every logical qubit `a ∈ μ` of its blocks
(`Kind.laneMat`), a measurement reads one outcome for every logical qubit
(`RGadgets.lread`), and a preparation prepares every logical qubit of its block.

`RGadgets.IsLogical.rect_step` transfers these identities to the rectangle of every location of
every circuit, as a step between encoded states with discarded qubits
(`Noiseless.RegEncState`), the simulated state on the logical systems `μ → F2` of the blocks being
acted on by the operation of the location on every logical qubit (`Op.laneMat`).

Source: Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` acting on the `K_{r_l}`
logical qubits of a block (transversal gates acting on all of them at once);
Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of gadgets); Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 10.1.3 and Section 14.3.

## Main definitions

* `FTQCLean.Tower.Kind.laneMat`, `FTQCLean.Tower.Op.laneMat`: an operation on every logical qubit.
* `FTQCLean.Tower.RGadgets.IsLogical`: logical register gadgets.
* `FTQCLean.Tower.RGadgets.rframeStep`: one step of the decoder of a lane.

## Main statements

* `FTQCLean.Tower.RGadgets.IsLogical.rect_step`: the step of a rectangle on encoded states.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

open Noiseless

namespace Noiseless

variable (B Λ : Type) [Fintype B] [DecidableEq B] [DecidableEq Λ] [Zero Λ]

/-- The encoder of a block that is not yet prepared, for the logical basis `Λ`: `|0…0⟩⟨0|`. -/
noncomputable def regFreshEnc : Matrix (B → F2) Λ ℂ :=
  fun z w => if z = 0 ∧ w = 0 then 1 else 0

/-- The projection `|0⟩⟨0|` of a logical system with basis `Λ`. -/
noncomputable def regFreshProj : Matrix Λ Λ ℂ := fun w w' => if w = 0 ∧ w' = 0 then 1 else 0

variable {B Λ}

/-- The Gram matrix of the encoder of an unprepared block is `|0⟩⟨0|`. -/
theorem conjTranspose_regFreshEnc_mul :
    (regFreshEnc B Λ)ᴴ * regFreshEnc B Λ = regFreshProj Λ := by
  ext w w'
  simp only [Matrix.mul_apply, conjTranspose_apply, regFreshEnc, regFreshProj]
  rw [Finset.sum_eq_single 0 (fun z _ hz => by simp [hz]) (by simp)]
  by_cases hw : w = 0 <;> by_cases hw' : w' = 0 <;> simp [hw, hw']

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Anc : Type} [Fintype Anc] [DecidableEq Anc]
  [Fintype Λ]

omit [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q] [Fintype Λ] in
variable (Q Λ) in
/-- The initial simulated vector `|0…0⟩` of the logical systems with basis `Λ`. -/
noncomputable abbrev regVac : (Q → Λ) → ℂ := Pi.single 0 1

/-- The encoder of unprepared blocks maps `|0…0⟩` to `|0…0⟩`. -/
theorem regEnc_regFreshEnc_mulVec_vac :
    regEnc (Anc := Anc) (fun _ : Q => regFreshEnc B Λ) *ᵥ regVac Λ Q =
      Gadgets.vac (Q × B ⊕ Anc) := by
  funext y
  change (regEnc _ *ᵥ (Pi.single 0 1 : (Q → Λ) → ℂ)) y =
    (Pi.single 0 1 : (Q × B ⊕ Anc → F2) → ℂ) y
  rw [mulVec_single_one, col_apply, Pi.single_apply]
  simp only [regEnc, regFreshEnc, Pi.zero_apply, and_true]
  by_cases hy : y = 0
  · subst hy
    simp only [Pi.zero_apply, implies_true, ↓reduceIte, one_mul]
    exact prod_eq_one fun q _ => ite_eq_left rfl
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ a, y (.inr a) = 0
    · obtain ⟨q, hq⟩ : ∃ q, blk y q ≠ 0 := by
        by_contra hc
        push Not at hc
        refine hy (funext fun t => ?_)
        rcases t with ⟨q, b⟩ | a
        · exact congrFun (hc q) b
        · exact h1 a
      rw [ite_eq_left h1, one_mul]
      exact prod_eq_zero (mem_univ q) (ite_eq_right hq)
    · rw [ite_eq_right h1, zero_mul]

/-- The projection `|0⟩⟨0|` of one logical system fixes `|0…0⟩`. -/
theorem placeAt_regFreshProj_mulVec_vac (q : Q) :
    ManyBody.placeAt (X := fun _ : Q => Λ) q (regFreshProj Λ) *ᵥ regVac Λ Q =
      regVac Λ Q := by
  funext σ
  change (_ *ᵥ (Pi.single 0 1 : (Q → Λ) → ℂ)) σ = (Pi.single 0 1 : (Q → Λ) → ℂ) σ
  rw [mulVec_single_one, col_apply, Pi.single_apply, ManyBody.placeAt_apply]
  simp only [regFreshProj, Pi.zero_apply, and_true]
  by_cases hσ : σ = 0
  · subst hσ
    simp
  · rw [ite_eq_right hσ]
    by_cases h : ∀ u, u ≠ q → σ u = 0
    · rw [ite_eq_left h, ite_eq_right]
      intro hq
      exact hσ (funext fun u => if hu : u = q then hu ▸ hq else h u hu)
    · rw [ite_eq_right h]

end Noiseless

/-! ### Operations on every logical qubit -/

variable {μ : Type} [Fintype μ] [DecidableEq μ]

namespace Kind

/-- **An operation of kind `k` on every logical qubit**: the Kronecker product over `a ∈ μ` of the
branch operator of `k` with outcome `b a`, as a matrix on the configurations of `k.arity`
logical systems of `μ` qubits (Yamasaki–Koashi, arXiv:2207.08826v3, `CNOT^{⊗K}`, `H^{⊗K}`,
`measZ^{⊗K}` on registers). -/
noncomputable def laneMat (k : Kind) (b : μ → F2) :
    Matrix (Fin k.arity → μ → F2) (Fin k.arity → μ → F2) ℂ :=
  fun x y => ∏ a, (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (b a) (fun j => x j a)
    (fun j => y j a)

/-- A kind that does not measure has the branch operator `0` on every logical qubit for every
nonzero outcome. -/
theorem laneMat_eq_zero {k : Kind} (hk : ¬k.IsMeas) {b : μ → F2} (hb : b ≠ 0) :
    k.laneMat b = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, b a ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  have h1 : b a = 1 := by
    revert ha
    generalize b a = c
    decide +revert
  ext x y
  simp only [laneMat, Matrix.zero_apply]
  refine prod_eq_zero (mem_univ a) ?_
  rw [h1, Op.locMat_one_of_not_isMeas hk]
  rfl

end Kind

namespace Op

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The operation `o` on every logical qubit of its blocks**: `Kind.laneMat` placed on the
logical systems of the blocks of `o`. -/
noncomputable def laneMat (o : Op Q) (b : μ → F2) : Matrix (Q → μ → F2) (Q → μ → F2) ℂ :=
  ManyBody.placeAlong (X := fun _ : Q => μ → F2) o.qubit (o.kind.laneMat b)

/-- Placing a one-site matrix along an injection places it at the image site, for the basis
`Λ` at every site (the basis-`Λ` form of `Op.placeAlong_placeAt`). -/
theorem placeAlong_placeAt_basis {Q' : Type} [Fintype Q'] [DecidableEq Q'] {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] (e : Q ↪ Q') (j : Q) (K : Matrix Λ Λ ℂ) :
    ManyBody.placeAlong (X := fun _ : Q' => Λ) e (ManyBody.placeAt (X := fun _ : Q => Λ) j K) =
      ManyBody.placeAt (X := fun _ : Q' => Λ) (e j) K := by
  ext σ τ
  rw [ManyBody.placeAlong_apply, ManyBody.placeAt_apply, ManyBody.placeAt_apply]
  by_cases h : ∀ u, u ≠ e j → σ u = τ u
  · rw [ite_eq_left h, ite_eq_left fun v hv => h v fun hv' => hv j hv'.symm,
      ite_eq_left fun u hu => h (e u) fun h' => hu (e.injective h')]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨v, hv, hne⟩ := h
    split_ifs with h1 h2
    · by_cases hr : ∃ u, e u = v
      · obtain ⟨u, rfl⟩ := hr
        exact absurd (h2 u fun h' => hv (h' ▸ rfl)) hne
      · push Not at hr
        exact absurd (h1 v hr) hne
    · rfl
    · rfl

end Op

namespace RGadgets

variable (G : RGadgets μ)

/-- **Logical register gadgets**: properties of the fixed fragments of one level of encoding
into blocks carrying the logical qubits `μ`, each an identity of matrices on the qubits of one
fragment (the register form of `Gadgets.IsLogical`; Aliferis–Gottesman–Preskill, §3, for the
gadgets of Yamasaki–Koashi, arXiv:2207.08826v3, acting on all the `K_{r_l}` logical qubits of a
block at once). -/
structure IsLogical where
  /-- The encoder of one block with a Pauli frame. -/
  enc : Symp G.toGadgets.B F2 → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ
  /-- The encoders are isometries. -/
  enc_isometry : ∀ f, (enc f)ᴴ * enc f = 1
  /-- The encoder of a block measured with the outcomes `m`. -/
  measEnc : Kind → (μ → F2) → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ
  /-- A measured block is in `|0…0⟩` (its state is part of the junk of the measurement). -/
  measEnc_zero : ∀ k m z w, measEnc k m z w ≠ 0 → z = 0
  /-- The encoder of a measured block fixes the outcomes of the measurement. -/
  measEnc_proj : ∀ k, k.IsMeas → ∀ m (j : Fin k.arity),
    ManyBody.placeAt (X := fun _ : Fin k.arity => μ → F2) j ((measEnc k m)ᴴ * measEnc k m) *
        k.laneMat m = k.laneMat m
  /-- The junk state of the ancillas of a gate fragment. -/
  gateJunk : ∀ k, Symp (Fin k.arity × G.toGadgets.B) F2 → ((G.toGadgets.gate k).Loc → F2) →
    (G.toGadgets.GAnc → F2) → ℂ
  /-- **Gates**: the gate fragment of a kind that neither prepares nor measures acts on encoded
  blocks as the gate on every logical qubit, with the tracked frames. -/
  gate_unitary : ∀ k, ¬k.IsPrep → ¬k.IsMeas → ∀ (g : Fin k.arity → Symp G.toGadgets.B F2) t,
    (G.toGadgets.gate k).locOp t *
        regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun j => enc (g j)) =
      junkMat Function.Embedding.inr (gateJunk k (gatherFrame g) t)
        (regEncLoc (G.toGadgets.gateBlk k) Sum.inr
          fun j => enc (blockFrame (G.toGadgets.track k (gatherFrame g) t) j)) *
        k.laneMat 0
  /-- **Preparations**: the gate fragment of a preparation maps the blocks and logical qubits in
  `|0…0⟩` to the prepared encoded blocks, with the tracked frames. -/
  gate_prep : ∀ k, k.IsPrep → ∀ t,
    (G.toGadgets.gate k).locOp t *
        regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun _ => regFreshEnc G.toGadgets.B (μ → F2)) =
      junkMat Function.Embedding.inr (gateJunk k 0 t)
        (regEncLoc (G.toGadgets.gateBlk k) Sum.inr
          fun j => enc (blockFrame (G.toGadgets.track k 0 t) j)) *
        (k.laneMat 0 *
          ManyBody.placeAt (X := fun _ : Fin k.arity => μ → F2) ⟨0, k.arity_pos⟩
            (regFreshProj (μ → F2)))
  /-- The junk states of a gate fragment that is not a measurement have total squared norm `1`. -/
  sum_gateJunk : ∀ k, ¬k.IsMeas → ∀ fin, ∑ t, vecNormSq (gateJunk k fin t) = 1
  /-- The junk state of all the qubits of a measurement fragment. -/
  measJunk : ∀ k, Symp (Fin k.arity × G.toGadgets.B) F2 → ((G.toGadgets.gate k).Loc → F2) →
    (Fin k.arity × G.toGadgets.B ⊕ G.toGadgets.GAnc → F2) → ℂ
  /-- **Measurements**: the gate fragment of a measurement maps the encoded block to its junk
  state and acts on every logical qubit as the projection onto the outcome read off. -/
  gate_meas : ∀ k, k.IsMeas → ∀ (g : Fin k.arity → Symp G.toGadgets.B F2) t,
    (G.toGadgets.gate k).locOp t *
        regEncLoc (G.toGadgets.gateBlk k) Sum.inr (fun j => enc (g j)) =
      junkMat (Function.Embedding.refl _) (measJunk k (gatherFrame g) t)
        (regEncLoc (G.toGadgets.gateBlk k) Sum.inr
          fun _ => measEnc k (G.lread k (gatherFrame g) t)) *
        k.laneMat (G.lread k (gatherFrame g) t)
  /-- The junk states of the records of a measurement read off as `b` have total squared norm
  `1`. -/
  sum_measJunk : ∀ k, k.IsMeas → ∀ fin b,
    ∑ t with G.lread k fin t = b, vecNormSq (measJunk k fin t) = 1
  /-- The junk state of the ancillas of error correction. -/
  ecJunk : Symp G.toGadgets.B F2 → (G.toGadgets.ec.Loc → F2) → (G.toGadgets.EAnc → F2) → ℂ
  /-- **Error correction** maps the block encoded with a frame to the block encoded with the
  tracked frame. -/
  ec_correct : ∀ f t, G.toGadgets.ec.locOp t *
      regEncLoc G.toGadgets.ecBlk Sum.inr (fun _ => enc f) =
    junkMat Function.Embedding.inr (ecJunk f t)
      (regEncLoc G.toGadgets.ecBlk Sum.inr fun _ => enc (G.toGadgets.ecTrack f t))
  /-- The junk states of error correction have total squared norm `1`. -/
  sum_ecJunk : ∀ f, ∑ t, vecNormSq (ecJunk f t) = 1

variable {Out : Type} (C : Circ Out)

/-- **One step of the decoder of a lane** on the record `x` of the rectangle of `L`, from the
tracked frames `f`: the tracked frames after the rectangle (those of `Gadgets.frameStep`) and the
decoded outcomes of the logical qubits of `L`. -/
noncomputable def rframeStep (L : C.Loc) (f : C.Q → Symp G.toGadgets.B F2)
    (x : G.toGadgets.RectLoc (C.frag.op L).kind → F2) :
    (C.Q → Symp G.toGadgets.B F2) × (μ → F2) :=
  ((G.toGadgets.frameStep C L f x).1, if (C.frag.op L).kind.IsMeas then
    G.lread _ (gatherFrame fun j => f ((C.frag.op L).qubit j)) (fun y => x (.inl y)) else 0)

namespace IsLogical

variable {G} {C} (H : G.IsLogical)

/-- **The error corrections of a rectangle** on encoded states (the register form of
`Gadgets.IsLogical.ec_steps`). -/
theorem ec_steps (L : C.Loc) (x : G.toGadgets.RectLoc (C.frag.op L).kind → F2)
    (mid : Symp (Fin (C.frag.op L).kind.arity × G.toGadgets.B) F2) :
    ∀ (l : List (Fin (C.frag.op L).kind.outArity)), l.Nodup →
      ∀ (D : Finset (G.toGadgets.EncQ C)) (ω : C.Q → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ)
        (c : ℝ) (Φ : (G.toGadgets.EncQ C → F2) → ℂ) (ψ : (C.Q → μ → F2) → ℂ),
        RegEncState D ω c Φ ψ →
      (∀ j ∈ l, ω (Gadgets.ecQubit C L j) =
        H.enc (blockFrame mid (Fin.castLE (Kind.outArity_le_arity _) j))) →
      (∀ j ∈ l, ∀ s, G.toGadgets.embEC C L j s ∉ D) →
      ∃ (D' : Finset (G.toGadgets.EncQ C)) (ω' : C.Q → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ),
        RegEncState D' ω'
        (c * (l.map fun j => vecNormSq (H.ecJunk (blockFrame mid (Fin.castLE
          (Kind.outArity_le_arity _) j)) fun e => x (.inr (j, e)))).prod)
        (listOp (fun j => ManyBody.placeAlong (X := fun _ : G.toGadgets.EncQ C => F2)
          (G.toGadgets.embEC C L j) (G.toGadgets.ec.locOp fun e => x (.inr (j, e)))) l *ᵥ Φ)
        ψ ∧
        D ⊆ D' ∧ (∀ t ∈ D', t ∉ D → ∃ a, t = .inr (L, a)) ∧
        (∀ j ∈ l, ω' (Gadgets.ecQubit C L j) = H.enc (G.toGadgets.ecTrack (blockFrame mid
          (Fin.castLE (Kind.outArity_le_arity _) j)) fun e => x (.inr (j, e)))) ∧
        ∀ q, (∀ j ∈ l, Gadgets.ecQubit C L j ≠ q) → ω' q = ω q := by
  intro l
  induction l with
  | nil =>
    intro _ D ω c Φ ψ h _ _
    refine ⟨D, ω, ?_, subset_refl _, fun t ht ht' => absurd ht ht', fun j hj => absurd hj
      List.not_mem_nil, fun _ _ => rfl⟩
    simpa using h
  | cons j l ih =>
    intro hnd D ω c Φ ψ h hin hD
    have hj : j ∉ l := (List.nodup_cons.1 hnd).1
    set fr := blockFrame mid (Fin.castLE (Kind.outArity_le_arity _) j)
    set t : G.toGadgets.ec.Loc → F2 := fun e => x (.inr (j, e))
    have hK : G.toGadgets.ec.locOp t * regEncLoc (G.toGadgets.ecReg C L j).blkL
        (G.toGadgets.ecReg C L j).ancL (fun p => ω ((G.toGadgets.ecReg C L j).ι p)) =
        junkMat Function.Embedding.inr (H.ecJunk fr t)
          (regEncLoc (G.toGadgets.ecReg C L j).blkL (G.toGadgets.ecReg C L j).ancL
            fun _ => H.enc (G.toGadgets.ecTrack fr t)) *
          (1 : Matrix (Unit → μ → F2) (Unit → μ → F2) ℂ) := by
      rw [Matrix.mul_one]
      have : (fun p => ω ((G.toGadgets.ecReg C L j).ι p)) = fun _ => H.enc fr :=
        funext fun _ => hin j List.mem_cons_self
      rw [this]
      exact H.ec_correct fr t
    have h1 := h.lift (G.toGadgets.ecReg C L j) (hD j List.mem_cons_self) _ _ _ _ _ hK
    rw [ManyBody.placeAlong_one, one_mulVec] at h1
    obtain ⟨D', ω', h', hsub, hnew, hval, hoff⟩ := ih (List.nodup_cons.1 hnd).2 _ _ _ _ _ h1
      (fun j' hj' => by
        change Function.extend (Function.Embedding.punit (Gadgets.ecQubit C L j)) _ ω _ = _
        rw [Gadgets.extend_punit, Function.update_of_ne fun h' =>
          (ne_of_mem_of_not_mem hj' hj) (Gadgets.ecQubit_injective L h')]
        exact hin j' (List.mem_cons_of_mem _ hj'))
      (fun j' hj' s hs => by
        rcases mem_union.1 hs with hs | hs
        · exact hD j' (List.mem_cons_of_mem _ hj') s hs
        · obtain ⟨e, -, he⟩ := mem_map.1 hs
          exact Gadgets.embEC_ne_inr (ne_of_mem_of_not_mem hj' hj) s e he.symm)
    refine ⟨D', ω', ?_, subset_union_left.trans hsub, fun t' ht' ht'D => ?_, ?_, ?_⟩
    · rw [listOp_cons, ← mulVec_mulVec, List.map_cons, List.prod_cons, ← mul_assoc]
      exact h'
    · by_cases h1t : t' ∈ D ∪ univ.map (Function.Embedding.inr.trans (G.toGadgets.ecReg C L j).e)
      · rcases mem_union.1 h1t with h2 | h2
        · exact absurd h2 ht'D
        · obtain ⟨e, -, rfl⟩ := mem_map.1 h2
          exact ⟨_, rfl⟩
      · exact hnew t' ht' h1t
    · intro j' hj'
      rcases List.mem_cons.1 hj' with rfl | hj'
      · rw [hoff _ fun j'' hj'' h'' => hj (by rwa [Gadgets.ecQubit_injective L h''] at hj'')]
        change Function.extend (Function.Embedding.punit (Gadgets.ecQubit C L j')) _ ω _ = _
        rw [Gadgets.extend_punit, Function.update_self]
      · exact hval j' hj'
    · intro q hq
      rw [hoff q fun j' hj' => hq j' (List.mem_cons_of_mem _ hj')]
      change Function.extend (Function.Embedding.punit (Gadgets.ecQubit C L j)) _ ω _ = _
      rw [Gadgets.extend_punit, Function.update_of_ne (hq j List.mem_cons_self).symm]

/-- The weight of the gate fragment of a rectangle: the squared norm of its junk state. -/
noncomputable def gateWt (L : C.Loc) (f : C.Q → Symp G.toGadgets.B F2)
    (x : G.toGadgets.RectLoc (C.frag.op L).kind → F2) : ℝ :=
  if (C.frag.op L).kind.IsMeas then
    vecNormSq (H.measJunk _ (gatherFrame fun j => f ((C.frag.op L).qubit j)) fun y => x (.inl y))
  else vecNormSq (H.gateJunk _ (gatherFrame fun j => f ((C.frag.op L).qubit j)) fun y => x (.inl y))

/-- **The gate fragment of a rectangle** on encoded states (the register form of
`Gadgets.IsLogical.gate_step`). -/
theorem gate_step (L : C.Loc) (f : C.Q → Symp G.toGadgets.B F2)
    (x : G.toGadgets.RectLoc (C.frag.op L).kind → F2)
    {D : Finset (G.toGadgets.EncQ C)} {ω : C.Q → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ} {c : ℝ}
    {Φ : (G.toGadgets.EncQ C → F2) → ℂ} {ψ : (C.Q → μ → F2) → ℂ} (h : RegEncState D ω c Φ ψ)
    (hin : ∀ j, ω ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsPrep then
      regFreshEnc G.toGadgets.B (μ → F2) else H.enc (f ((C.frag.op L).qubit j)))
    (hD : ∀ s, G.toGadgets.embGate C L s ∉ D)
    (hfresh : (C.frag.op L).kind.IsPrep → ∀ j,
      ManyBody.placeAt (X := fun _ : C.Q => μ → F2) ((C.frag.op L).qubit j)
        (regFreshProj (μ → F2)) *ᵥ ψ = ψ)
    (hzero : (C.frag.op L).kind.IsPrep → ∀ j, f ((C.frag.op L).qubit j) = 0) :
    ∃ (D' : Finset (G.toGadgets.EncQ C)) (ω' : C.Q → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ),
      RegEncState D' ω' (c * H.gateWt L f x)
      (ManyBody.placeAlong (X := fun _ : G.toGadgets.EncQ C => F2) (G.toGadgets.embGate C L)
        ((G.toGadgets.gate _).locOp fun y => x (.inl y)) *ᵥ Φ)
      ((C.frag.op L).laneMat (G.rframeStep C L f x).2 *ᵥ ψ) ∧
      D ⊆ D' ∧ (∀ t ∈ D', t ∉ D → (∃ a, t = .inr (L, .inl a)) ∨
        ((C.frag.op L).kind.IsMeas ∧ ∃ j b, t = .inl ((C.frag.op L).qubit j, b))) ∧
      (∀ j, ω' ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsMeas then
        H.measEnc (C.frag.op L).kind (G.rframeStep C L f x).2
        else H.enc (blockFrame (G.toGadgets.track _
          (gatherFrame fun j => f ((C.frag.op L).qubit j)) (fun y => x (.inl y))) j)) ∧
      ∀ q, (¬∃ j, (C.frag.op L).qubit j = q) → ω' q = ω q := by
  set r := G.toGadgets.gateReg C L
  set g : Fin (C.frag.op L).kind.arity → Symp G.toGadgets.B F2 :=
    fun j => f ((C.frag.op L).qubit j)
  set t : (G.toGadgets.gate (C.frag.op L).kind).Loc → F2 := fun y => x (.inl y)
  have hoff : ∀ (ω' : Fin (C.frag.op L).kind.arity → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ) q,
      (¬∃ j, (C.frag.op L).qubit j = q) → Function.extend r.ι ω' ω q = ω q :=
    fun ω' q hq => Function.extend_apply' _ _ _ hq
  have hon : ∀ (ω' : Fin (C.frag.op L).kind.arity → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ) j,
      Function.extend r.ι ω' ω ((C.frag.op L).qubit j) = ω' j :=
    fun ω' j => (C.frag.op L).qubit.injective.extend_apply _ _ j
  have hnewM : ∀ t', t' ∈ D ∪ univ.map ((Function.Embedding.refl _).trans r.e) → t' ∉ D →
      (∃ a, t' = .inr (L, .inl a)) ∨ ∃ j b, t' = .inl ((C.frag.op L).qubit j, b) := by
    intro t' ht ht'
    obtain ⟨u, -, rfl⟩ := mem_map.1 ((mem_union.1 ht).resolve_left ht')
    rcases u with ⟨j, b⟩ | a'
    · exact .inr ⟨j, b, rfl⟩
    · exact .inl ⟨a', rfl⟩
  have hnewG : ∀ t', t' ∈ D ∪ univ.map ((Function.Embedding.inr).trans r.e) → t' ∉ D →
      ∃ a, t' = .inr (L, .inl a) := by
    intro t' ht ht'
    obtain ⟨u, -, rfl⟩ := mem_map.1 ((mem_union.1 ht).resolve_left ht')
    exact ⟨u, rfl⟩
  by_cases hm : (C.frag.op L).kind.IsMeas
  · have hp := Kind.not_isPrep_of_isMeas hm
    have hin' : (fun p => ω (r.ι p)) = fun j => H.enc (g j) :=
      funext fun j => (hin j).trans (ite_eq_right hp)
    have hK := H.gate_meas _ hm g t
    rw [← hin'] at hK
    have h1 := h.lift r hD _ _ _ _ _ hK
    have hbit : (G.rframeStep C L f x).2 = G.lread _ (gatherFrame g) t := ite_eq_left hm
    have hw : H.gateWt L f x = vecNormSq (H.measJunk _ (gatherFrame g) t) := ite_eq_left hm
    have hψ : (C.frag.op L).laneMat (G.rframeStep C L f x).2 *ᵥ ψ =
        ManyBody.placeAlong (X := fun _ : C.Q => μ → F2) r.ι
          ((C.frag.op L).kind.laneMat (G.lread _ (gatherFrame g) t)) *ᵥ ψ := by
      rw [hbit]
      rfl
    rw [← hw, ← hψ] at h1
    refine ⟨_, _, h1, subset_union_left, fun t' ht ht' => ?_, fun j => ?_,
      fun q hq => hoff _ q hq⟩
    · rcases hnewM t' ht ht' with h2 | h2
      · exact .inl h2
      · exact .inr ⟨hm, h2⟩
    · rw [hon, ite_eq_left hm, hbit]
  · have hbit : (G.rframeStep C L f x).2 = 0 := ite_eq_right hm
    have hw : H.gateWt L f x = vecNormSq (H.gateJunk _ (gatherFrame g) t) := ite_eq_right hm
    by_cases hp : (C.frag.op L).kind.IsPrep
    · have hin' : (fun p => ω (r.ι p)) = fun _ => regFreshEnc G.toGadgets.B (μ → F2) :=
        funext fun j => (hin j).trans (ite_eq_left hp)
      have hg0 : gatherFrame g = 0 := by
        rw [show g = fun _ => 0 from funext (hzero hp)]
        funext p
        rcases p with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      have hK := H.gate_prep _ hp t
      rw [← hin', ← hg0] at hK
      have h1 := h.lift r hD _ _ _ _ _ hK
      have hψ : (C.frag.op L).laneMat (G.rframeStep C L f x).2 *ᵥ ψ =
          ManyBody.placeAlong (X := fun _ : C.Q => μ → F2) r.ι
            ((C.frag.op L).kind.laneMat 0 *
              ManyBody.placeAt (X := fun _ : Fin (C.frag.op L).kind.arity => μ → F2)
                ⟨0, Kind.arity_pos _⟩ (regFreshProj (μ → F2))) *ᵥ ψ := by
        rw [ManyBody.placeAlong_mul, ← mulVec_mulVec, Op.placeAlong_placeAt_basis]
        change _ = ManyBody.placeAlong (X := fun _ : C.Q => μ → F2) (C.frag.op L).qubit _ *ᵥ
          (ManyBody.placeAt (X := fun _ : C.Q => μ → F2) ((C.frag.op L).qubit _)
            (regFreshProj (μ → F2)) *ᵥ ψ)
        rw [hfresh hp, hbit]
        rfl
      rw [← hw, ← hψ] at h1
      refine ⟨_, _, h1, subset_union_left, fun t' ht ht' => .inl (hnewG t' ht ht'),
        fun j => ?_, fun q hq => hoff _ q hq⟩
      rw [hon, ite_eq_right hm]
    · have hin' : (fun p => ω (r.ι p)) = fun j => H.enc (g j) :=
        funext fun j => (hin j).trans (ite_eq_right hp)
      have hK := H.gate_unitary _ hp hm g t
      rw [← hin'] at hK
      have h1 := h.lift r hD _ _ _ _ _ hK
      have hψ : (C.frag.op L).laneMat (G.rframeStep C L f x).2 *ᵥ ψ =
          ManyBody.placeAlong (X := fun _ : C.Q => μ → F2) r.ι
            ((C.frag.op L).kind.laneMat 0) *ᵥ ψ := by
        rw [hbit]
        rfl
      rw [← hw, ← hψ] at h1
      refine ⟨_, _, h1, subset_union_left, fun t' ht ht' => .inl (hnewG t' ht ht'),
        fun j => ?_, fun q hq => hoff _ q hq⟩
      rw [hon, ite_eq_right hm]

/-- The weight of a rectangle: the squared norms of the junk states of its gate fragment and its
error corrections. -/
noncomputable def wt (L : C.Loc) (f : C.Q → Symp G.toGadgets.B F2)
    (x : G.toGadgets.RectLoc (C.frag.op L).kind → F2) : ℝ :=
  H.gateWt L f x * ∏ j : Fin (C.frag.op L).kind.outArity,
    vecNormSq (H.ecJunk (blockFrame (G.toGadgets.track _
      (gatherFrame fun j => f ((C.frag.op L).qubit j)) (fun y => x (.inl y)))
        (Fin.castLE (Kind.outArity_le_arity _) j)) fun e => x (.inr (j, e)))

/-- **The step of a rectangle on encoded states** (the register form of
`Gadgets.IsLogical.rect_step`): the rectangle of `L` with record `x` maps an encoded state to an
encoded state, the simulated state being acted on by the operation of `L` on every logical qubit
with the decoded outcomes, and the weight multiplied by the weight of the rectangle. -/
theorem rect_step (L : C.Loc) (f : C.Q → Symp G.toGadgets.B F2)
    (x : G.toGadgets.RectLoc (C.frag.op L).kind → F2)
    {D : Finset (G.toGadgets.EncQ C)} {ω : C.Q → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ} {c : ℝ}
    {Φ : (G.toGadgets.EncQ C → F2) → ℂ} {ψ : (C.Q → μ → F2) → ℂ} (h : RegEncState D ω c Φ ψ)
    (hin : ∀ j, ω ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsPrep then
      regFreshEnc G.toGadgets.B (μ → F2) else H.enc (f ((C.frag.op L).qubit j)))
    (hD : ∀ s, G.toGadgets.embGate C L s ∉ D) (hDec : ∀ j s, G.toGadgets.embEC C L j s ∉ D)
    (hfresh : (C.frag.op L).kind.IsPrep → ∀ j,
      ManyBody.placeAt (X := fun _ : C.Q => μ → F2) ((C.frag.op L).qubit j)
        (regFreshProj (μ → F2)) *ᵥ ψ = ψ)
    (hzero : (C.frag.op L).kind.IsPrep → ∀ j, f ((C.frag.op L).qubit j) = 0) :
    ∃ (D' : Finset (G.toGadgets.EncQ C)) (ω' : C.Q → Matrix (G.toGadgets.B → F2) (μ → F2) ℂ),
      RegEncState D' ω' (c * H.wt L f x) (G.toGadgets.rectOp C L x *ᵥ Φ)
      ((C.frag.op L).laneMat (G.rframeStep C L f x).2 *ᵥ ψ) ∧
      D ⊆ D' ∧ (∀ t ∈ D', t ∉ D → (∃ a, t = .inr (L, a)) ∨
        ((C.frag.op L).kind.IsMeas ∧ ∃ j b, t = .inl ((C.frag.op L).qubit j, b))) ∧
      (∀ j, ω' ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsMeas then
        H.measEnc (C.frag.op L).kind (G.rframeStep C L f x).2
        else H.enc ((G.rframeStep C L f x).1 ((C.frag.op L).qubit j))) ∧
      ∀ q, (¬∃ j, (C.frag.op L).qubit j = q) → ω' q = ω q := by
  obtain ⟨D1, ω1, h1, hsub1, hnew1, hon1, hoff1⟩ := H.gate_step L f x h hin hD hfresh hzero
  set mid := G.toGadgets.track _ (gatherFrame fun j => f ((C.frag.op L).qubit j))
    (fun y => x (.inl y))
  have hEmpty : (C.frag.op L).kind.IsMeas → ∀ j : Fin (C.frag.op L).kind.outArity, False :=
    fun hm j => by
      have := j.isLt
      have h0 := Kind.outArity_of_isMeas hm
      omega
  obtain ⟨D2, ω2, h2, hsub2, hnew2, hval2, hoff2⟩ := H.ec_steps L x mid
    (List.finRange _) (List.nodup_finRange _) D1 ω1 _ _ _ h1
    (fun j _ => by
      by_cases hm : (C.frag.op L).kind.IsMeas
      · exact (hEmpty hm j).elim
      · exact (hon1 _).trans (ite_eq_right hm))
    (fun j _ s hs => by
      by_cases hsD : G.toGadgets.embEC C L j s ∈ D
      · exact hDec j s hsD
      · rcases hnew1 _ hs hsD with ⟨a, ha⟩ | ⟨hm, -⟩
        · rcases s with b | e
          · exact Sum.inl_ne_inr ha
          · change (Sum.inr (L, .inr (_, e)) : G.toGadgets.EncQ C) = _ at ha
            simp at ha
        · exact hEmpty hm j)
  refine ⟨D2, ω2, ?_, hsub1.trans hsub2, fun t ht htD => ?_, fun i => ?_, fun q hq => ?_⟩
  · rw [Gadgets.rectOp_eq, ← mulVec_mulVec, wt, ← mul_assoc, Fin.prod_univ_def]
    exact h2
  · by_cases ht1 : t ∈ D1
    · rcases hnew1 t ht1 htD with ⟨a, rfl⟩ | h'
      · exact .inl ⟨_, rfl⟩
      · exact .inr h'
    · exact .inl (hnew2 t ht ht1)
  · by_cases hm : (C.frag.op L).kind.IsMeas
    · rw [hoff2 _ fun j _ => (hEmpty hm j).elim, hon1, ite_eq_left hm, ite_eq_left hm]
    · have hi : i.val < (C.frag.op L).kind.outArity := by
        rw [Kind.outArity_of_not_isMeas hm]
        exact i.isLt
      have hq : Gadgets.ecQubit C L ⟨i.val, hi⟩ = (C.frag.op L).qubit i := rfl
      rw [← hq, hval2 _ (List.mem_finRange _), ite_eq_right hm, hq]
      change _ = H.enc ((G.toGadgets.frameStep C L f x).1 ((C.frag.op L).qubit i))
      rw [Gadgets.frameStep_fst_qubit, dite_eq_left hi]
      rfl
  · rw [hoff2 q fun j _ hj => hq ⟨_, hj⟩, hoff1 q hq]

end IsLogical

end RGadgets

end FTQCLean.Tower
