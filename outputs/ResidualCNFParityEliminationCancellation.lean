import ResidualCNFParityEliminationLiveFixture

/-! Backward reachability can retain arbitrarily many XOR outputs that cancel exactly. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)

def copyLeft (i : Nat) := 3*i+2
def copyRight (i : Nat) := 3*i+3
def cancelOutput (i : Nat) := 3*i+4

def cancelGroup (i : Nat) : List Binding :=
  [(copyLeft i,0,1),(copyRight i,0,1),(cancelOutput i,copyLeft i,copyRight i)]

def cancelDefinitions (n : Nat) : List Binding := (List.range n).flatMap cancelGroup

def cancelUnits (n : Nat) (bit : Bool) : CNF Nat :=
  (List.range n).map fun i => [(cancelOutput i,bit)]

def cancelFixture (n : Nat) (bit : Bool) : CNF Nat :=
  header (cancelDefinitions n) ++ cancelUnits n bit

private theorem cancel_ordered (n : Nat) :
    ∀ d ∈ cancelDefinitions n, d.2.1 < d.2.2 ∧ d.2.2 < d.1 := by
  intro d used
  obtain ⟨i,_,group⟩ := List.mem_flatMap.mp used
  simp only [cancelGroup,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl <;>
    simp [copyLeft,copyRight,cancelOutput]

private theorem cancel_ports (n : Nat) : PortsEarlier (cancelDefinitions n) :=
  fun d used => ⟨(cancel_ordered n d used).1.trans (cancel_ordered n d used).2,
    (cancel_ordered n d used).2⟩

theorem cancel_output_false {n : Nat} {a : Assignment}
    (model : (header (cancelDefinitions n)).eval a = true) (i : Nat) (small : i < n) :
    a (cancelOutput i) = false := by
  have read (d : Binding) (used : d ∈ cancelGroup i) :
      a d.1 = (a d.2.1 ^^ a d.2.2) := by
    apply (PolarityProjection.xorRows_exact ..).mp
    exact (CNF.eval_flatMap_eq_true_iff ..).mp model d
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr small,used⟩)
  have left : a (copyLeft i) = (a 0 ^^ a 1) :=
    read (copyLeft i,0,1) (by simp [cancelGroup])
  have right : a (copyRight i) = (a 0 ^^ a 1) :=
    read (copyRight i,0,1) (by simp [cancelGroup])
  have same : a (cancelOutput i) = (a (copyLeft i) ^^ a (copyRight i)) :=
    read (cancelOutput i,copyLeft i,copyRight i) (by simp [cancelGroup])
  rw [same,left,right,Bool.xor_self]

theorem cancel_true_unsat {n : Nat} (positive : 0 < n) : ¬ (cancelFixture n true).Satisfiable := by
  rintro ⟨a,yes⟩
  have both : (header (cancelDefinitions n)).eval a = true ∧ (cancelUnits n true).eval a = true := by
    simpa only [cancelFixture,CNF.eval_append,Bool.and_eq_true] using yes
  have used : [(cancelOutput 0,true)] ∈ cancelUnits n true := List.mem_map.mpr ⟨0,List.mem_range.mpr positive,rfl⟩
  have observed := (CNF.eval_eq_true_iff ..).mp both.2 _ used
  simp [cancel_output_false both.1 0 positive] at observed

private theorem unit_not_header (defs : List Binding) (l : Literal Nat) : [l] ∉ header defs := by
  intro used
  obtain ⟨d,_,row⟩ := List.mem_flatMap.mp used
  simp [PolarityProjection.xorRows] at row

private theorem cancel_strip_units (n : Nat) (bit : Bool) :
    strip (cancelDefinitions n) (cancelFixture n bit) = cancelUnits n bit := by
  unfold strip cancelFixture
  rw [List.filter_append]
  have emptied : ((header (cancelDefinitions n)).filter (fun r => !(header (cancelDefinitions n)).contains r)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    simp [used]
  rw [emptied,List.nil_append]
  apply List.filter_eq_self.mpr
  intro r used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  simp [unit_not_header]

private theorem seeds_units (n : Nat) (bit : Bool) : (cancelUnits n bit).flatMap seed = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro r used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  simp [seed]

theorem cancel_discovered (n : Nat) (bit : Bool) :
    discover (cancelFixture n bit) = cancelDefinitions n := by
  unfold discover cancelFixture
  rw [List.flatMap_append,seeds_header _ (cancel_ordered n),seeds_units,List.append_nil]
  apply List.filter_eq_self.mpr
  intro d used
  apply (bindingPresent_iff ..).mpr
  intro r inOne
  obtain ⟨e,one,hit⟩ := List.mem_flatMap.mp inOne
  have key := List.mem_singleton.mp one
  subst e
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨d,used,hit⟩)

theorem cancel_all_outputs_needed (n : Nat) (bit : Bool) :
    ∀ d ∈ cancelDefinitions n,
      d.1 ∈ neededNames (cancelDefinitions n) (strip (cancelDefinitions n) (cancelFixture n bit)).vars := by
  rw [cancel_strip_units]
  let roots := (cancelUnits n bit).vars
  have closed := neededNames_least (cancelDefinitions n) roots (cancel_ports n)
  intro d used
  obtain ⟨i,seen,group⟩ := List.mem_flatMap.mp used
  have var : cancelOutput i ∈ roots :=
    CNF.mem_vars.mpr ⟨[(cancelOutput i,bit)],List.mem_map.mpr ⟨i,seen,rfl⟩,bit,by simp⟩
  have output := closed.1 var
  have rootIn : (cancelOutput i,copyLeft i,copyRight i) ∈ cancelDefinitions n :=
    List.mem_flatMap.mpr ⟨i,seen,by simp [cancelGroup]⟩
  have inputs := closed.2.1 _ rootIn output
  simp only [cancelGroup,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl
  · exact inputs.1
  · exact inputs.2
  · exact output

theorem dropUnused_cancelFixture (n : Nat) (bit : Bool) :
    dropUnused (cancelFixture n bit) = cancelFixture n bit := by
  have empty : hiddenDefinitions (cancelDefinitions n) (cancelFixture n bit) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d used
    rw [List.contains_iff_mem.mpr (cancel_all_outputs_needed n bit d used)]
    decide
  unfold dropUnused
  rw [cancel_discovered,empty]
  simp [dropAcyclic,strip,header]

theorem cancelFixture_clause_count (n : Nat) (bit : Bool) : (cancelFixture n bit).length = 13*n := by
  have groups (xs : List Nat) : (xs.flatMap cancelGroup).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,cancelGroup,List.length_cons,List.length_nil,ih]
      omega
  have head (defs : List Binding) : (header defs).length = 4*defs.length := by
    induction defs with
    | nil => rfl
    | cons d rest ih =>
      simp only [header,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
        PolarityProjection.xorRows] at ih ⊢
      omega
  have size : (cancelDefinitions n).length = 3*n := by
    simpa only [cancelDefinitions,List.length_range] using groups (List.range n)
  simp only [cancelFixture,List.length_append,head,cancelUnits,List.length_map,List.length_range,size]
  omega

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.cancel_true_unsat
#print axioms CanonicalResidual.ParityElimination.dropUnused_cancelFixture
