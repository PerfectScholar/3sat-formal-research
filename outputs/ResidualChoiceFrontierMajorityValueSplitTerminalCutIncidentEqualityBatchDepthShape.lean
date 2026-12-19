import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.DepthChain

open SignedSharing (Triple Form Source rowHolds)

def vertex (i : Nat) : Nat := 2*i+1

def auxiliary (i : Nat) : Nat := 2*i+2

def previous (k i : Nat) : Nat := if i = k then 0 else vertex (i-1)

def upper (i : Nat) : Triple := (0,auxiliary i,vertex i)

def lower (k i : Nat) : Triple := (vertex i,previous k i,auxiliary i)

def rows (k n : Nat) : Form := (List.range' k n).flatMap fun i => [upper i,lower k i]

theorem vertex_not_auxiliary (i j : Nat) : vertex i ≠ auxiliary j := by
  unfold vertex auxiliary
  omega

theorem previous_not_auxiliary (k i j : Nat) : previous k i ≠ auxiliary j := by
  by_cases h : i = k <;> simp [previous,h,vertex,auxiliary]; omega

theorem mem_rows {k n : Nat} {r : Triple} :
    r ∈ rows k n ↔ ∃ i,k ≤ i ∧ i < k+n ∧ (r = upper i ∨ r = lower k i) := by
  simp only [rows,List.mem_flatMap,List.mem_range'_1,List.mem_cons,List.not_mem_nil,or_false,and_assoc]

theorem rows_length (k n : Nat) : (rows k n).length = 2*n := by
  have count (s length : Nat) :
      ((List.range' s length).flatMap fun i => [upper i,lower k i]).length = 2*length := by
    induction length generalizing s with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_succ,List.flatMap_cons,List.length_append,ih]
      simp
      omega
  exact count k n

theorem rows_names {k n p : Nat} (used : p ∈ Pivot.names (rows k n)) :
    p = 0 ∨ (∃ j,k ≤ j ∧ j < k+n ∧ p = vertex j) ∨
      (∃ j,k ≤ j ∧ j < k+n ∧ p = auxiliary j) := by
  obtain ⟨r,listed,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨i,lo,hi,kind⟩ := mem_rows.mp listed
  rcases kind with rfl | rfl
  · simp only [upper,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inr ⟨i,lo,hi,a⟩)
    · exact Or.inr (Or.inl ⟨i,lo,hi,a⟩)
  · simp only [lower,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with a | a | a
    · exact Or.inr (Or.inl ⟨i,lo,hi,a⟩)
    · by_cases h : i = k
      · exact Or.inl (by simpa [previous,h] using a)
      · exact Or.inr (Or.inl ⟨i-1,by omega,by omega,by simpa [previous,h] using a⟩)
    · exact Or.inr (Or.inr ⟨i,lo,hi,a⟩)

theorem zero_incident {k n : Nat} {r : Triple} (listed : r ∈ Pivot.incident (rows k n) 0) :
    (∃ i,r = upper i) ∨ r = lower k k := by
  obtain ⟨used,seen⟩ := List.mem_filter.mp listed
  obtain ⟨i,_,_,kind⟩ := mem_rows.mp used
  rcases kind with rfl | rfl
  · exact Or.inl ⟨i,rfl⟩
  · apply Or.inr
    have seen := (Pivot.mentions_exact ..).mp seen
    have eq : i = k := by
      by_contra off
      simp [lower,previous,off,vertex,auxiliary] at seen
    subst i
    rfl

theorem auxiliary_incident {k n j : Nat} {r : Triple}
    (listed : r ∈ Pivot.incident (rows k n) (auxiliary j)) :
    r = upper j ∨ r = lower k j := by
  obtain ⟨used,seen⟩ := List.mem_filter.mp listed
  obtain ⟨i,_,_,kind⟩ := mem_rows.mp used
  have seen := (Pivot.mentions_exact ..).mp seen
  rcases kind with rfl | rfl
  · have same : i = j := by simp only [upper,vertex,auxiliary] at seen; omega
    subst i
    exact Or.inl rfl
  · have same : i = j := by
      by_cases start : i = k <;> simp only [lower,previous,start,ite_true,ite_false,vertex,auxiliary] at seen <;> omega
    subst i
    exact Or.inr rfl

theorem vertex_incident {k n j : Nat} {r : Triple}
    (listed : r ∈ Pivot.incident (rows k n) (vertex j)) :
    r = upper j ∨ r = lower k j ∨ r = lower k (j+1) := by
  obtain ⟨used,seen⟩ := List.mem_filter.mp listed
  obtain ⟨i,lo,_,kind⟩ := mem_rows.mp used
  have seen := (Pivot.mentions_exact ..).mp seen
  rcases kind with rfl | rfl
  · have same : i = j := by simp only [upper,vertex,auxiliary] at seen; omega
    subst i
    exact Or.inl rfl
  · have same : i = j ∨ i = j+1 := by
      by_cases start : i = k <;> simp only [lower,previous,start,ite_true,ite_false,vertex,auxiliary] at seen <;> omega
    rcases same with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem zero_separates {k n x : Nat} (apart : 0 ≠ x) (off : x ≠ vertex k) :
    recognizes (rows k n) 0 x = false := by
  apply Bool.eq_false_iff.mpr
  intro known
  let a (i : Nat) : Bool := i == x
  have zero : a 0 = false := by simp [a,apart]
  have model : Source (Pivot.incident (rows k n) 0) a := by
    intro r h
    rcases zero_incident h with ⟨i,rfl⟩ | rfl
    · by_cases y : auxiliary i = x
      · have z : vertex i ≠ x := fun eq => vertex_not_auxiliary i i (eq.trans y.symm)
        exact Or.inr (zero.trans (by simp [a,z] : a (vertex i) = false).symm)
      · exact Or.inl (zero.trans (by simp [a,y] : a (auxiliary i) = false).symm)
    · have bit : a (vertex k) = false := by simp [a,off.symm]
      exact Or.inl (by simp [lower,previous,bit,zero])
  have xTrue : a x = true := by simp [a]
  have xFalse := (recognizes_fixed ..).mp known a model zero
  rw [xTrue] at xFalse
  contradiction

theorem auxiliary_separates {k n j x : Nat} (apart : auxiliary j ≠ x) :
    recognizes (rows k n) (auxiliary j) x = false := by
  apply Bool.eq_false_iff.mpr
  intro known
  let a (i : Nat) : Bool := i != auxiliary j
  have zero : a (auxiliary j) = false := by simp [a]
  have vTrue : a (vertex j) = true := bne_iff_ne.mpr (vertex_not_auxiliary j j)
  have model : Source (Pivot.incident (rows k n) (auxiliary j)) a := by
    intro r h
    rcases auxiliary_incident h with rfl | rfl
    · have rootTrue : a 0 = true := bne_iff_ne.mpr (by unfold auxiliary; omega)
      exact Or.inr (rootTrue.trans vTrue.symm)
    · have prevTrue : a (previous k j) = true := bne_iff_ne.mpr (previous_not_auxiliary k j j)
      exact Or.inl (vTrue.trans prevTrue.symm)
  have xTrue : a x = true := by simp [a,apart.symm]
  have xFalse := (recognizes_fixed ..).mp known a model zero
  rw [xTrue] at xFalse
  contradiction

private def vertexModel (j x v : Nat) : Bool :=
  Decidable.decide (v = x ∨ (x = 0 ∧ v = auxiliary j) ∨ (x = vertex (j+1) ∧ v = auxiliary (j+1)))

theorem vertex_separates {k n j x : Nat} (lo : k ≤ j) (apart : vertex j ≠ x)
    (off : j ≠ k ∨ x ≠ 0) : recognizes (rows k n) (vertex j) x = false := by
  apply Bool.eq_false_iff.mpr
  intro known
  let a := vertexModel j x
  have pivot : a (vertex j) = false := by
    apply decide_eq_false
    unfold vertex auxiliary at *
    omega
  have model : Source (Pivot.incident (rows k n) (vertex j)) a := by
    intro r used
    rcases vertex_incident used with rfl | rfl | rfl
    · cases h : a 0 with
      | false => exact Or.inr (h.trans pivot.symm)
      | true =>
        have same : x = 0 := by
          have code : 0 = x ∨ (x = 0 ∧ 0 = auxiliary j) ∨ (x = vertex (j+1) ∧ 0 = auxiliary (j+1)) :=
            of_decide_eq_true h
          unfold auxiliary at code
          omega
        have hk : a (auxiliary j) = true := by
          exact decide_eq_true (Or.inr (Or.inl ⟨same,rfl⟩))
        exact Or.inl (h.trans hk.symm)
    · cases h : a (previous k j) with
      | false => exact Or.inl (pivot.trans h.symm)
      | true =>
        have zero : a (auxiliary j) = false := by
          apply Bool.eq_false_iff.mpr
          intro both
          change vertexModel j x (previous k j) = true at h
          change vertexModel j x (auxiliary j) = true at both
          by_cases start : j = k <;>
            simp only [vertexModel,decide_eq_true_eq,previous,start,ite_true,ite_false,vertex,auxiliary] at h both <;>
            omega
        exact Or.inr (pivot.trans zero.symm)
    · have link : previous k (j+1) = vertex j := by
        have h : j+1 ≠ k := by omega
        simp [previous,h]
      cases h : a (vertex (j+1)) with
      | false =>
        change a (vertex (j+1)) = a (previous k (j+1)) ∨ _
        exact Or.inl (h.trans (by simpa only [link] using pivot : a (previous k (j+1)) = false).symm)
      | true =>
        have same : x = vertex (j+1) := by
          have code : vertex (j+1) = x ∨ (x = 0 ∧ vertex (j+1) = auxiliary j) ∨
              (x = vertex (j+1) ∧ vertex (j+1) = auxiliary (j+1)) := of_decide_eq_true h
          unfold vertex auxiliary at code
          unfold vertex
          omega
        have hit : a (auxiliary (j+1)) = true :=
          decide_eq_true (Or.inr (Or.inr ⟨same,rfl⟩))
        exact Or.inr (h.trans hit.symm)
  have xTrue : a x = true := decide_eq_true (Or.inl rfl)
  have xFalse := (recognizes_fixed ..).mp known a model pivot
  rw [xTrue] at xFalse
  contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.DepthChain
