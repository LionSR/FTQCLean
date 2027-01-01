import FTQCLean.FT.Counting.LatticeSurgery.SurfaceSeamParallelThreshold

/-! Physical support, zero noise, uniformity and disjoint-region composition. -/

open Finset Matrix SurfaceComputation LatticeSurgery.Seam LatticeSurgery.Seam.Parallel

-- Two marks at a single joint CNOT, including Paulis on both outputs.
private def gate : Slot 1 := .inr (.inl ⟨.inl 0, .inl ⟨.inl (.inl 0), by
  change (Sum.inl (Sum.inl 0) : Bond 1) ∈ gates (.inl 0)
  decide⟩⟩)
private def pair : Label gate := ⟨fun _ => 1, fun _ => 1, 3⟩

example : Supported {(0, gate)} (fun _ => [⟨gate, pair⟩, ⟨gate, pair⟩] : History 1 0) := by
  intro i f hf
  have hi : i = 0 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hf
  subst f
  simp [hi]

-- A nonzero split fault cannot create a wrong incoming branch on its own.
example (m T : ℕ) : ¬ Bad (∅ : Finset (Place m T)) := by
  classical
  rintro ⟨fs, o, h, t, b, ψ, supp, enc, nz, wrong⟩
  obtain ⟨C, wit, paid⟩ := physical_witness fs o h t b enc nz wrong
  rw [subset_empty.mp supp.sources_subset] at paid
  have hpos : 0 < Time.distance m T := by simp [Time.distance]
  simp only [filter_empty, card_empty, mul_zero] at paid
  have := wit.size
  omega

-- The zero-rate endpoint is included, even for a single round.
open scoped Classical in
example {m T : ℕ} {w : Finset (Place m T) → ℝ}
    (hw : IsLocalStochastic w (fun _ => 0)) : failureMass w = 0 := by
  have h := failureMass_le le_rfl threshold_pos hw
  have hn : (Time.distance m T + 1) / 2 ≠ 0 := by simp [Time.distance]
  exact le_antisymm (by simpa [ComposableFT.clusterBound, effectiveRate, zero_pow hn] using h)
    (sum_nonneg fun Φ _ => hw.nonneg Φ)

-- Choose the distance before choosing the adversarial physical law.
open scoped Classical in
example {p ε : ℝ} (hp : 0 ≤ p) (small : p < threshold) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ w : Finset (Place n n) → ℝ,
      IsLocalStochastic w (fun _ => p) → failureMass w < ε :=
  physical_threshold (roundIndex := id) (c := 1) (d := 1) hp small
    (fun _ => le_rfl) (fun _ => by simp) hε

-- Disjoint physical regions give a product bound under one global law.
open scoped Classical in
example {Ω Loc : Type} [Fintype Ω] [Fintype Loc] [DecidableEq Loc] {path : Ω → Finset Loc}
    {p : ℝ} (hp : 0 ≤ p) (small : p < threshold) {d : ℕ} (hd : 1 ≤ d)
    (a b : Place (d - 1) (d - 1) ↪ Loc) (disj : Disjoint (univ.map a) (univ.map b))
    (x y : Ω → Finset (Place (d - 1) (d - 1)))
    (hx : ∀ ω, (x ω).map a ⊆ path ω) (hy : ∀ ω, (y ω).map b ⊆ path ω)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) :
    ∑ ω with Bad (x ω) ∧ Bad (y ω), μ ω ≤ (uniformBound 12 10 (effectiveRate p) d) ^ 2 := by
  rw [sq]
  exact Witnessed.prob_le hμ noise (Witnessed.and (fun _ => hp) disj
    (witnessed_uniform hd a hp small x hx) (witnessed_uniform hd b hp small y hy))
