import ResidualColourPortPhaseJoin

namespace CanonicalResidual.ColourApexFold.PortPhaseJoin

def Yes (p : Prepared) (same : Bool) : Prop :=
  guard p.1 same = true ∧ ∀ r ∈ p.2,query (p.1,r) same = some true

def No (p : Prepared) (same : Bool) : Prop :=
  guard p.1 same = false ∨ ∃ r ∈ p.2,query (p.1,r) same = some false

theorem collect_yes (p : Prepared) (same : Bool) : slot (collect p) same = some true ↔ Yes p same := by
  rw [collect_at]
  cases ready : guard p.1 same
  · simp [Yes,ready]
  · simp only [ite_true]
    change CutFactor.report (p.2.map fun r => query (p.1,r) same) = some true ↔ _
    constructor
    · intro hit
      exact ⟨ready,fun r used => CutFactor.report_true hit _ (List.mem_map_of_mem used)⟩
    · rintro ⟨_,all⟩
      apply CutFactor.report_all_true
      rintro _ present
      obtain ⟨r,used,rfl⟩ := List.mem_map.mp present
      exact all r used

theorem collect_no (p : Prepared) (same : Bool) : slot (collect p) same = some false ↔ No p same := by
  rw [collect_at]
  cases ready : guard p.1 same
  · simp [No,ready]
  · simp only [ite_true]
    change CutFactor.report (p.2.map fun r => query (p.1,r) same) = some false ↔ _
    constructor
    · intro hit
      exact .inr (List.mem_map.mp (CutFactor.report_false hit))
    · rintro (bad | ⟨r,used,refutes⟩)
      · simp [ready] at bad
      · have contains : (p.2.map fun r => query (p.1,r) same).contains (some false) = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r,used,refutes⟩)
        rw [CutFactor.report,ite_eq_left contains]

theorem at_pair_yes (q : PortPhaseForce.Cut) :
    atPair q = some true ↔ ∃ same,Yes (q,TilePartialScan.parts (TwoPortProjection.Discovery.frame q)) same := by
  have votes (a b : Verdict) : ColourDomain.combine a b = some true ↔ a = some true ∨ b = some true := by
    revert a b
    decide +kernel
  rw [atPair,finish,votes]
  let p : Prepared := (q,TilePartialScan.parts (TwoPortProjection.Discovery.frame q))
  have e : (slot (collect p) true = some true ∨ slot (collect p) false = some true) ↔
      ∃ same,Yes p same := by
    rw [collect_yes,collect_yes]
    exact ⟨fun h => h.elim (fun yes => ⟨true,yes⟩) (fun yes => ⟨false,yes⟩),
      fun ⟨b,yes⟩ => by cases b; exact .inr yes; exact .inl yes⟩
  exact e

theorem at_pair_no (q : PortPhaseForce.Cut) :
    atPair q = some false ↔ ∀ same,No (q,TilePartialScan.parts (TwoPortProjection.Discovery.frame q)) same := by
  have votes (a b : Verdict) : ColourDomain.combine a b = some false ↔ a = some false ∧ b = some false := by
    revert a b
    decide +kernel
  rw [atPair,finish,votes]
  let p : Prepared := (q,TilePartialScan.parts (TwoPortProjection.Discovery.frame q))
  have e : (slot (collect p) true = some false ∧ slot (collect p) false = some false) ↔
      ∀ same,No p same := by
    rw [collect_no,collect_no]
    exact ⟨fun h b => by cases b; exact h.2; exact h.1,fun h => ⟨h true,h false⟩⟩
  exact e

theorem at_pair_none (q : PortPhaseForce.Cut) :
    atPair q = none ↔
      (¬ ∃ same,Yes (q,TilePartialScan.parts (TwoPortProjection.Discovery.frame q)) same) ∧
      (¬ ∀ same,No (q,TilePartialScan.parts (TwoPortProjection.Discovery.frame q)) same) := by
  rw [← at_pair_yes,← at_pair_no]
  rcases atPair q with _ | (_ | _) <;> simp

end CanonicalResidual.ColourApexFold.PortPhaseJoin
