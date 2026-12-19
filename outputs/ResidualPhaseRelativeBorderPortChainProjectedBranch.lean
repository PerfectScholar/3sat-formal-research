import ResidualPhaseRelativeBorderPortChainProjectedPins

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

open Cslib.Logic.PL Cslib.Logic.PL.CSP

abbrev Place := Nat × Nat
abbrev BitPair := Bool × Bool

def bitPairs : List BitPair := [(false,false),(false,true),(true,false),(true,true)]

def seen (c : Constraint Table Nat) (i j : Place) (b : BitPair) : Bool :=
  c.rel.rows.any (fun r => (r.getD i.2 false == b.1) && (r.getD j.2 false == b.2))

def exclusions (c : Constraint Table Nat) (i j : Place) : CNF Nat :=
  (bitPairs.filter fun b => !seen c i j b).map fun b => [(i.1,!b.1),(j.1,!b.2)]

def localShadow (c : Constraint Table Nat) : CNF Nat :=
  c.scope.zipIdx.flatMap fun i => c.scope.zipIdx.flatMap fun j => exclusions c i j

def shadow (f : Tables) : CNF Nat := f.flatMap localShadow

theorem mentions_exclusion {f : Tables} {c : Constraint Table Nat} (used : c∈f) {i j : Place}
    (hi : i∈c.scope.zipIdx) (hj : j∈c.scope.zipIdx) (b : BitPair) (absent : seen c i j b=false) :
    [(i.1,!b.1),(j.1,!b.2)]∈shadow f := by
  refine List.mem_flatMap.mpr ⟨c,used,List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,?_⟩⟩⟩
  refine List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨?_,by simp [absent]⟩,rfl⟩
  obtain ⟨a,d⟩ := b
  cases a <;> cases d <;> simp [bitPairs]

theorem shadow_binary (f : Tables) : Binary (shadow f) := by
  intro clause used
  obtain ⟨c,_,listed⟩ := List.mem_flatMap.mp used
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp listed
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
  exact le_rfl

private theorem mapped_bit (ns : List Nat) (a : Nat → Bool) {p : Place} (pin : p∈ns.zipIdx) :
    (ns.map a).getD p.2 false=a p.1 := by
  obtain ⟨v,i⟩ := p
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp pin)
  rw [List.getD_eq_getElem _ _ (by simpa using bound),List.getElem_map]

theorem shadow_sound {f : Tables} {a : Nat → Bool} (model : f.eval Table.sem a=true) :
    (shadow f).eval a=true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro clause used
  obtain ⟨c,hc,listed⟩ := List.mem_flatMap.mp used
  obtain ⟨i,hi,ii⟩ := List.mem_flatMap.mp listed
  obtain ⟨j,hj,jj⟩ := List.mem_flatMap.mp ii
  obtain ⟨⟨x,y⟩,vals,rfl⟩ := List.mem_map.mp jj
  have absent := (List.mem_filter.mp vals).2
  have keep : c.scope.map a∈c.rel.rows := (Table.sem_eq_true.mp (List.all_eq_true.mp model c hc)).2
  have neither : ¬(a i.1=x ∧ a j.1=y) := by
    intro both
    have witness : seen c i j (x,y)=true := List.any_eq_true.mpr ⟨_,keep,by
      change ((c.scope.map a).getD i.2 false == x) && ((c.scope.map a).getD j.2 false == y)
      rw [mapped_bit _ a hi,mapped_bit _ a hj,both.1,both.2]
      simp⟩
    simp [witness] at absent
  have neg (s t : Bool) (diff : s≠t) : s= !t := by cases s <;> cases t <;> simp_all
  apply (Clause.eval_eq_true_iff _ _).mpr
  by_cases hx : a i.1=x
  · exact ⟨(j.1,!y),by simp,neg _ _ (fun hy => neither ⟨hx,hy⟩)⟩
  · exact ⟨(i.1,!x),by simp,neg _ _ hx⟩

def probePins (query : Tables × Pins) : Bool :=
  (solveTables (condition query.2 query.1)).getD false

theorem probePins_sound {g : Tables} (shape : Shape g) {p : Pins}
    (hit : probePins (g,p)=true) : g.Satisfiable Table.sem := by
  cases residual : solveTables (condition p g) with
  | none => simp [probePins,residual] at hit
  | some b =>
    have yes : b=true := by simpa [probePins,residual] using hit
    obtain ⟨a,model⟩ := (solveTables_sound residual).mp yes
    exact ⟨a,((condition_eval p g shape.formed a).mp model).1⟩

theorem probePins_complete {g : Tables} (shape : Shape g) {a : Nat → Bool}
    (model : g.eval Table.sem a=true) :
    probePins (g,(selected g).map (fun v => (v,a v)))=true := by
  let pins := (selected g).map (fun v => (v,a v))
  have cover (c : Constraint Table Nat) (used : c∈g) (nonempty : c.rel.rows≠[])
      (rejected : Cslib.Complexity.CSP.EdgeSolver.checkConstraint c=false) :
      ∃ p∈pins, p.1∈c.scope := by
    obtain ⟨v,inside,chosen⟩ := selected_cover g shape.scopes used nonempty rejected
    exact ⟨(v,a v),List.mem_map_of_mem chosen,inside⟩
  have modelKeeps : ∀ v∈g.vars, permits pins v (a v)=true := by
    intro v _
    apply (permits_iff ..).mpr
    rintro _ hp same
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
    exact congrArg a same.symm
  obtain ⟨b,result⟩ := condition_complete g shape pins cover
  have yes := (solveTables_sound result).mpr
    ⟨a,(condition_eval pins g shape.formed a).mpr ⟨model,modelKeeps⟩⟩
  change (solveTables (condition pins g)).getD false=true
  simp [result,yes]

def candidates (g : Tables) : Option Candidates :=
  run (shadow g,g.length+1) (selected g)

def ask (g : Tables) (rows : Candidates) : Bool := rows.any fun p => probePins (g,p)

def runPart (g : Tables) : Option Bool := (candidates g).map (ask g)

theorem runPart_capped (g : Tables) :
    (∃ b, runPart g=some b) ↔ (projection (shadow g) (selected g)).length≤g.length+1 := by
  rw [runPart,candidates,run_exact (shadow_binary g)]
  unfold fit
  split <;> simp_all

theorem runPart_sound {g : Tables} (shape : Shape g) {b : Bool} (hit : runPart g=some b) :
    b=true ↔ g.Satisfiable Table.sem := by
  cases phase : candidates g with
  | none => simp [runPart,phase] at hit
  | some rows =>
    have count := run_some (shadow_binary g) phase
    have same : b=ask g rows := by simpa [runPart,phase] using hit.symm
    rw [same,ask,List.any_eq_true]
    constructor
    · rintro ⟨p,_,success⟩
      exact probePins_sound shape success
    · rintro ⟨a,model⟩
      refine ⟨_,?_,probePins_complete shape model⟩
      rw [count.1]
      exact (projection_exact (shadow_binary g) _ _).mpr ⟨a,shadow_sound model,rfl⟩

theorem old_budget_implies_new (g : Tables) (budget : within (g,selected g)=true) :
    ∃ b, runPart g=some b :=
  (runPart_capped g).mpr ((projection_length_le _ _).trans (of_decide_eq_true budget))

def runParts (f : Tables) : Option Bool :=
  Components.settle ((Components.parts f).map runPart)

theorem runParts_sound {f : Tables} (shape : Shape f) {b : Bool} (answer : runParts f=some b) :
    b=true ↔ f.Satisfiable Table.sem := by
  have localSound (g : Tables) (used : g∈Components.parts f) {r : Bool} (hit : runPart g=some r) :
      r=true ↔ g.Satisfiable Table.sem := by
    obtain ⟨zone,_,rfl⟩ := List.mem_map.mp used
    exact runPart_sound (Components.part_shape f shape zone) hit
  unfold runParts Components.settle at answer
  split at answer
  · rename_i rejected
    obtain rfl := Option.some.inj answer
    obtain ⟨g,used,no⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejected)
    refine ⟨fun h => by contradiction,fun sat => ?_⟩
    exact (localSound g used no).mpr ((Components.parts_sat shape.scopes).mp sat g used)
  · split at answer
    · rename_i accepted
      obtain rfl := Option.some.inj answer
      refine ⟨fun _ => (Components.parts_sat shape.scopes).mpr (fun g used => ?_),fun _ => rfl⟩
      have answer := List.all_eq_true.mp accepted _ (List.mem_map_of_mem used)
      exact (localSound g used (beq_iff_eq.mp answer)).mp rfl
    · simp at answer

theorem runParts_complete (f : Tables)
    (budget : ∀ g∈Components.parts f, (projection (shadow g) (selected g)).length≤g.length+1) :
    ∃ b, runParts f=some b := by
  unfold runParts Components.settle
  split
  · exact ⟨false,rfl⟩
  · rename_i noFalse
    have all : ((Components.parts f).map runPart).all (·==some true)=true := by
      apply List.all_eq_true.mpr
      intro code hc
      obtain ⟨g,used,rfl⟩ := List.mem_map.mp hc
      obtain ⟨b,hb⟩ := (runPart_capped g).mpr (budget g used)
      cases b
      · have member : some false∈(Components.parts f).map runPart := List.mem_map.mpr ⟨g,used,hb⟩
        exact (noFalse (List.contains_iff_mem.mpr member)).elim
      · simp [hb]
    simp [all]

def solve (net : Network) : Option Bool :=
  if narrow net then
    let f := Support.prepared net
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
      exact (runParts_sound (Support.prepared_shape width cap) answer).trans (Support.prepared_exact width)
    · simp at answer
  · simp at answer

theorem solve_complete {net : Network} (thin : narrow net=true)
    (cap : capCheck (Support.prepared net)=true)
    (budget : ∀ g∈Components.parts (Support.prepared net),
      (projection (shadow g) (selected g)).length≤g.length+1) :
    ∃ b, solve net=some b := by
  simpa [solve,thin,cap] using runParts_complete _ budget

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
