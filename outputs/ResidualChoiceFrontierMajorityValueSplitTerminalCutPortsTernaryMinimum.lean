import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsTernaryProjection

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary

open SignedSharing (Form Triple Source)

private theorem distinct_port_outside_pair {p : Triple} (different : Distinct p) (u v : Nat) :
    ∃ z ∈ ThreePortEdges.names p, z ≠ u ∧ z ≠ v := by
  classical
  obtain ⟨x,y,z⟩ := p
  obtain ⟨xy,xz,yz⟩ := different
  have counted : (ThreePortEdges.names (x,y,z)).toFinset.card = 3 := by
    simp [ThreePortEdges.names,xy,xz,yz]
  have small : ({u,v} : Finset Nat).card ≤ 2 := by
    by_cases eq : u = v <;> simp [eq]
  by_contra none
  have sub : (ThreePortEdges.names (x,y,z)).toFinset ⊆ ({u,v} : Finset Nat) := by
    intro k used
    by_contra missing
    have outside : k ≠ u ∧ k ≠ v := by simpa using missing
    exact none ⟨k,List.mem_toFinset.mp used,outside⟩
  have bound := Finset.card_le_card sub
  omega

/-- A single row, even with fresh variables, accepts a nonconstant boundary phase. -/
theorem one_row_mixed {p : Triple} (different : Distinct p) (r : Triple) :
    Fiber [r] p oddFirst ∨ Fiber [r] p oddSecond ∨ Fiber [r] p oddThird := by
  obtain ⟨v,port,offFirst,offSecond⟩ := distinct_port_outside_pair different r.1 r.2.1
  let a (x : Nat) := x == v
  have works : Source [r] a := by
    intro t ht
    have eq : t = r := by simpa using ht
    subst t
    have q := offFirst.symm
    have s := offSecond.symm
    exact Or.inl (by simp [a,q,s])
  obtain ⟨xy,xz,yz⟩ := different
  simp only [ThreePortEdges.names,List.mem_cons,List.not_mem_nil,or_false] at port
  rcases port with rfl | rfl | rfl
  · exact .inl ⟨a,works,by simp [a,ThreePortEdges.view,oddFirst,xy.symm,xz.symm]⟩
  · exact .inr (.inl ⟨a,works,by simp [a,ThreePortEdges.view,oddSecond,xy,yz.symm]⟩)
  · exact .inr (.inr ⟨a,works,by simp [a,ThreePortEdges.view,oddThird,xz,yz]⟩)

theorem summary_minimal {f : Form} {p : Triple} {bits : Phase}
    (different : Distinct p) (exactBits : Exact f p bits) :
    (summary p bits).length ≤ f.length := by
  obtain ⟨first,second,third⟩ := exactBits
  rcases f with _ | ⟨r,tail⟩
  · have available (v : Phase) : Fiber [] p v :=
      ⟨assignment p v [] [],fun _ h => (List.not_mem_nil h).elim,assigned_phase different v [] []⟩
    have f₁ := first.mpr (available oddFirst)
    have f₂ := second.mpr (available oddSecond)
    have f₃ := third.mpr (available oddThird)
    simp [summary,f₁,f₂,f₃]
  rcases tail with _ | ⟨t,tail⟩
  · have mixed : bits.1 = true ∨ bits.2.1 = true ∨ bits.2.2 = true := by
      rcases one_row_mixed different r with a | b | c
      · exact .inl (first.mpr a)
      · exact .inr (.inl (second.mpr b))
      · exact .inr (.inr (third.mpr c))
    obtain ⟨i,j,k⟩ := bits
    cases i <;> cases j <;> cases k <;> simp [summary] at mixed ⊢
  · have max := summary_count p bits
    simp only [List.length_cons]
    omega

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary
