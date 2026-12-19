import ResidualPhaseRelativeBorderPortChainBranchComponents

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Components

open Cslib.Logic.PL Cslib.Logic.PL.CSP

def runPart (g : Tables) : Option Bool :=
  let p : Prepared := (g,selected g)
  if within p then some (search p) else none

theorem runPart_sound {g : Tables} (shape : Shape g) {b : Bool} (answer : runPart g=some b) :
    b=true ↔ g.Satisfiable Table.sem := by
  unfold runPart at answer
  dsimp only at answer
  split at answer
  · rename_i budget
    obtain rfl := Option.some.inj answer
    exact search_exact g shape budget
  · simp at answer

theorem runPart_within {g : Tables} (budget : within (g,selected g)=true) :
    runPart g=some (search (g,selected g)) := by simp [runPart,budget]

def settle (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some false) then some false
  else if answers.all (· == some true) then some true else none

def runParts (f : Tables) : Option Bool := settle ((parts f).map runPart)

theorem runParts_sound {f : Tables} (shape : Shape f) {b : Bool} (answer : runParts f=some b) :
    b=true ↔ f.Satisfiable Table.sem := by
  unfold runParts settle at answer
  split at answer
  · rename_i rejected
    obtain rfl := Option.some.inj answer
    obtain ⟨g,used,no⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejected)
    obtain ⟨s,listed,rfl⟩ := List.mem_map.mp used
    have impossible : ¬ (part f s).Satisfiable Table.sem := by
      intro sat
      have wrong := (runPart_sound (part_shape f shape s) no).mpr sat
      contradiction
    refine ⟨fun h => by contradiction,fun sat => ?_⟩
    exact (impossible ((parts_sat shape.scopes).mp sat _ (List.mem_map_of_mem listed))).elim
  · split at answer
    · rename_i accepted
      obtain rfl := Option.some.inj answer
      refine ⟨fun _ => (parts_sat shape.scopes).mpr (fun g used => ?_),fun _ => rfl⟩
      have code := List.all_eq_true.mp accepted _ (List.mem_map_of_mem used)
      have good : runPart g=some true := beq_iff_eq.mp code
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
      exact (runPart_sound (part_shape f shape s) good).mp rfl
    · simp at answer

theorem runParts_complete (f : Tables)
    (budget : ∀ g∈parts f, within (g,selected g)=true) : ∃ b, runParts f=some b := by
  unfold runParts settle
  split
  · exact ⟨false,rfl⟩
  · rename_i noFalse
    have all : ((parts f).map runPart).all (·==some true)=true := by
      apply List.all_eq_true.mpr
      intro code hc
      obtain ⟨g,used,rfl⟩ := List.mem_map.mp hc
      have result := runPart_within (budget g used)
      cases val : search (g,selected g)
      · have member : some false∈(parts f).map runPart :=
          List.mem_map.mpr ⟨g,used,result.trans (congrArg some val)⟩
        exact (noFalse (List.contains_iff_mem.mpr member)).elim
      · simp [result,val]
    rw [ite_eq_left all]
    exact ⟨true,rfl⟩

def planned (g : Tables) : Nat := if within (g,selected g) then 2^(selected g).length else 0

theorem planned_exact (g : Tables) (budget : within (g,selected g)=true) :
    planned g=(Cslib.BitString.enumList (searchWidth (g,selected g))).length := by
  simp [planned,budget,(branch_count _ budget).1]

theorem planned_sum (f : Tables) (scopes : ∀ c∈f, c.scope≠[]) :
    ((parts f).map planned).sum≤2*f.length := by
  have localBound (g : Tables) (used : g∈parts f) : planned g≤2*g.length := by
    obtain ⟨s,seen,rfl⟩ := List.mem_map.mp used
    have positive : 0<(part f s).length := List.length_pos_iff.mpr (part_nonempty scopes seen)
    by_cases budget : within (part f s,selected (part f s))=true
    · have cap : 2^(selected (part f s)).length≤(part f s).length+1 := of_decide_eq_true budget
      simp only [planned,ite_eq_left budget]
      omega
    · simp [planned,budget]
  calc
    _ ≤ ((parts f).map fun g => 2*g.length).sum := List.sum_le_sum localBound
    _ = 2*f.length := by rw [List.sum_map_mul_left,parts_size scopes]

def solve (net : Network) : Option Bool :=
  if narrow net then
    let f := ParityLift.lift (tables net)
    if capCheck f then runParts f else none
  else none

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) :
    b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    dsimp only at answer
    split at answer
    · rename_i cap
      have width := (narrow_iff _).mp thin
      exact (runParts_sound (lift_shape net width cap) answer).trans
        ((ParityLift.lift_exact _).trans (tables_exact width))
    · simp at answer
  · simp at answer

theorem solve_complete {net : Network} (valid : Valid net)
    (budget : ∀ g∈parts (ParityLift.lift (tables net)), within (g,selected g)=true) :
    ∃ b, solve net=some b := by
  have thin := (narrow_iff _).mpr (fun gs used => by rw [scope_length]; exact (valid.1 gs used).2.1)
  have cap : capCheck (ParityLift.lift (tables net))=true := (capCheck_iff _).mpr (fun v =>
    ParityLift.lift_count_le _ (fun w => by rw [tables_count]; exact valid.2 w) v)
  simpa [solve,thin,cap] using runParts_complete _ budget

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Components
