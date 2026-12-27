import FTQCLean.FT.SurfaceCliffordTThreshold

/-! A public-client regression on both sides of the compiler. -/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam.Parallel SurfaceComputation
  SurfaceGrowth SurfaceDelivery Register Register.Logical

namespace SurfaceCliffordTTest

-- The logical branch uses H, T and CNOT before feedback. Both measurement
-- bits are returned. Even the selected second gate depends on the first bit.
private def program : Circuit 2 (F2 × F2) 6 :=
  .gate (.had 0) <| .gate (.phase 0) <| .gate (.cnot 0 1 (by decide)) <|
    .measure 0 fun b =>
    .gate (if b = 0 then .had 1 else .phase 1) <|
    .measure 1 fun c => .output (b, c)

private def selectSite : Act 3 → Fin 1 := fun _ => 0

example (m : ℕ) (ψ : State 2) :
    (program.compile selectSite).ideal (encode m ψ) = program.law ψ :=
  program.compile_correct selectSite m ψ

example (m : ℕ) (ψ : State 2) :
    mass (encode m ψ) = mass ψ ∧ Clean 0 (encode m ψ) ∧
      encode m ψ ∈ surfRegCode 3 m :=
  ⟨encode_mass _ _, encode_clean _ _, encode_mem _ _⟩

example (N₀ : ℝ) (h : 0 ≤ N₀) : 0 < cutoff N₀ := cutoff_pos h

-- One physical realization at d = 2 and r = 0. Give each step its own
-- addresses. Readout faults flip the indicated qubits and a faulty injection
-- replaces the T state by encoded zero. Other locations are quiet.
private abbrev Slot :=
  (Operation 1 1 ⊕ MemSlot 1 1) ⊕ (MemZSlot 1 1 ⊕ (SurfaceQubit 1 ⊕ Unit))
private abbrev Loc := Fin 48 × Slot
private abbrev Seed := Finset Loc

private def inj (i : Fin 48) : Loc := (i, .inr (.inr (.inr ())))

private def readAt (i : Fin 48) : SurfaceQubit 1 ↪ Loc :=
  ⟨fun q => (i, .inr (.inr (.inl q))), by intro x y h; simpa using h⟩

open scoped Classical in
private noncomputable def leaf (i : Fin 48) : GrownLeaf Seed Loc 1 where
  K := 0
  hK := rfl
  stage _ := Stage.minWeight (by omega) (fun _ => ∅) (fun _ => ∅) (fun _ => ∅) (fun _ => ∅)
    0 0 0 0 0 0 0 0
  emb := fun k => Fin.elim0 k
  Renc := {inj i}
  input Φ := if inj i ∈ Φ then Target.ket 1 .zero else magicPatch 1

private theorem sound (i : Fin 48) : (leaf i).Sound id 1 := by
  classical
  refine ⟨fun k => Fin.elim0 k, by simp [leaf], ?_⟩
  intro Φ h
  have hu : inj i ∉ Φ := h _ (by simp [leaf])
  simp only [leaf, ite_eq_right hu]
  rfl

private theorem live (i : Fin 48) (Φ : Seed) : (leaf i).state Φ ≠ 0 := by
  classical
  have eq : (leaf i).state Φ = (leaf i).input Φ := Matrix.one_mulVec _
  rw [eq]
  simp only [leaf]
  split_ifs
  · exact mt (mass_eq_zero_iff _).mpr (by rw [Target.norm]; exact one_ne_zero)
  · intro h
    have h0 := congrFun h 0
    rw [magicPatch, enc_apply_zero, GateTeleportation.magicStateT_apply, Pi.zero_apply] at h0
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by positivity))
      (rect 1 1).ket0_zero_ne h0

open scoped Classical in
private noncomputable def table (p : ℝ) : Table (id : Seed → Finset Loc) p 1 0 1 0 48 1 :=
  fun i _ => {
    scan := ⟨fun q => (i, .inl (.inl q)), by intro x y h; simpa using h⟩
    loc := fun _ => ∅
    fits := by simp
    merge := fun _ => ⟨fun _ => [], 0, 0⟩
    onPath := by simp [Faults.On]
    x := ⟨fun q => (i, .inl (.inr q)), by intro x y h; simpa using h⟩
    z := ⟨fun q => (i, .inr (.inl q)), by intro x y h; simpa using h⟩
    mem := fun _ => ⟨∅, ∅⟩
    fitsX := by simp
    fitsZ := by simp
    read := readAt i
    flips := fun Φ => univ.filter fun q => readAt i q ∈ Φ
    fitsRead := by
      intro Φ q h
      obtain ⟨v, hv, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hv).2
    factory := ⟨_, _, _, .leaf (leaf i) (sound i)⟩
  }

-- The law is arbitrary local stochastic, and the table has real readout and
-- injection marks. Its level-zero factory needs no liveness assumption.
open scoped Classical in
private theorem physical {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff 1)
    {w : Seed → ℝ} (noise : IsLocalStochastic w (fun _ => p))
    {ψ : State 2} (unit : mass ψ = 1) :
    IsProbDist (program.physical selectSite (Table.schedule (table p)) w ψ) ∧
      statDist (program.physical selectSite (Table.schedule (table p)) w ψ) (program.law ψ) ≤
        48 * (cost p 2 + injWeight 1 p) := by
  classical
  have law : pathLaw id w = w := by funext Φ; simp [pathLaw, sum_filter]
  obtain ⟨hs, hg, -⟩ := below zero_le_one hp small
  have hl : Table.Live (table p) w := fun i _ Φ _ _ => live i Φ
  have b := Register.output_bound (path := id) (d := 2) (by decide) hp hs hg noise.nonneg
    (by rwa [law]) (program.compile selectSite) (table p) hl (encode_mem 1 ψ)
    ((encode_mass 1 ψ).trans unit)
  refine ⟨b.1, ?_⟩
  rw [← program.compile_correct selectSite 1]
  simpa [cost, factoryBound, Circuit.physical] using b.2.2

-- A closed, noise-free realization of the entire client. No assumptions
-- about locations, delivery, normalization or the logical input are needed.
open scoped Classical in
example :
    statDist (program.physical selectSite (Table.schedule (table 0))
      (faultWeight fun _ => 0) (Logical.ket 0)) (program.law (Logical.ket 0)) = 0 := by
  have norm : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  have noise : IsLocalStochastic (faultWeight fun _ : Loc => 0) (fun _ => 0) :=
    isLocalStochastic_faultWeight (fun _ => le_rfl) (fun _ => zero_le_one)
  have b := (physical le_rfl (cutoff_pos zero_le_one) noise norm).2
  exact le_antisymm (by simpa [cost, uniformBound, ComposableFT.clusterBound, effectiveRate, injWeight] using b)
    (statDist_nonneg ..)

end SurfaceCliffordTTest
