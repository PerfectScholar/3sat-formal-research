import ResidualChoiceFrontierMajorityValueSplitMergeGraph

/-! Test endpoints using coordinates that every path between them must traverse. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge

theorem start_occurs {f : Form} {u : Nat} (h : u ∈ starts f) : u ∈ f.flatten := by
  obtain ⟨r,hr,first⟩ := List.mem_filterMap.mp h
  exact List.mem_flatten.mpr ⟨r,hr,List.mem_of_head? first⟩

theorem end_occurs {f : Form} {v : Nat} (h : v ∈ ends f) : v ∈ f.flatten := by
  obtain ⟨r,hr,last⟩ := List.mem_filterMap.mp h
  exact List.mem_flatten.mpr ⟨r,hr,List.mem_of_getLast? last⟩

def without (es : Edges) (w : Nat) : Edges := falseEdges es (fun v => v == w)
def induced (es : Edges) (vs : List Nat) : Edges := falseEdges es (fun v => !vs.contains v)

theorem edge_occurs {f : Form} {u v : Nat} (h : (u,v) ∈ edges f) :
    u ∈ f.flatten ∧ v ∈ f.flatten := by
  obtain ⟨r,hr,link⟩ := List.mem_flatMap.mp h
  have ⟨first,last⟩ := List.of_mem_zip link
  have second : v ∈ r := by
    cases r with
    | nil => contradiction
    | cons _ _ => exact List.mem_cons_of_mem _ last
  exact ⟨List.mem_flatten.mpr ⟨r,hr,first⟩,List.mem_flatten.mpr ⟨r,hr,second⟩⟩

theorem source_complement (f : Form) (vs : List Nat) :
    Source f (fun x => !vs.contains x) ↔ ¬ ∃ r ∈ f,r ⊆ vs := by
  constructor
  · intro source
    rintro ⟨r,hr,subset⟩
    obtain ⟨v,hv,bit⟩ := source r hr
    have used := subset hv
    simp [used] at bit
  · intro no r hr
    classical
    by_contra dead
    apply no
    refine ⟨r,hr,fun x hx => List.contains_iff_mem.mp ?_⟩
    cases bx : vs.contains x
    · exact (dead ⟨x,hx,by simp only [bx,Bool.not_false]⟩).elim
    · rfl

theorem faithful_iff_induced_contains_clause (f : Form) :
    Faithful f ↔ ∀ u ∈ starts f,∀ v ∈ ends f,∀ vs : List Nat,u ∈ vs → v ∈ vs →
      Walk (induced (edges f) vs) u v → ∃ r ∈ f,r ⊆ vs := by
  classical
  rw [merge_faithful_iff]
  constructor
  · intro safe u hu v hv vs inU inV path
    by_contra no
    have counter := (source_complement f vs).mpr no
    exact safe _ counter ⟨u,hu,v,hv,by simp [inU],by simp [inV],path⟩
  · intro cover b source
    rintro ⟨u,hu,v,hv,offU,offV,path⟩
    let vs := f.flatten.filter fun w => !b w
    have mem (w : Nat) (hw : w ∈ f.flatten) (off : b w = false) : w ∈ vs :=
      List.mem_filter.mpr ⟨hw,by simp [off]⟩
    have stays : Walk (induced (edges f) vs) u v := by
      apply Relation.ReflTransGen.mono _ _ _ path
      intro a z h
      obtain ⟨edge,offA,offZ⟩ := false_arc.mp h
      have ⟨usedA,usedZ⟩ := edge.elim edge_occurs (fun h => (edge_occurs h).symm)
      exact false_arc.mpr ⟨edge,by simp [mem a usedA offA],by simp [mem z usedZ offZ]⟩
    obtain ⟨r,hr,sub⟩ := cover u hu v hv vs (mem u (start_occurs hu) offU) (mem v (end_occurs hv) offV) stays
    obtain ⟨w,hw,on⟩ := source r hr
    have off : (!b w) = true := (List.mem_filter.mp (sub hw)).2
    simp [on] at off

def mandatory (f : Form) (u v : Nat) : List Nat :=
  f.flatten.dedup.filter fun w => w == u || w == v || !(connected (without (edges f) w) u v)

private theorem absent_connected {es : Edges} {u v : Nat} :
    connected es u v = false ↔ ¬ Walk es u v :=
  Bool.eq_false_iff.trans (not_congr (connected_exact es u v))

theorem mandatory_iff {f : Form} {u v w : Nat} :
    w ∈ mandatory f u v ↔ w ∈ f.flatten ∧ (w = u ∨ w = v ∨ ¬ Walk (without (edges f) w) u v) := by
  simp [mandatory,absent_connected,or_assoc]

theorem mandatory_false {f : Form} {b : Nat → Bool} {u v w : Nat}
    (hu : b u = false) (hv : b v = false) (path : Walk (falseEdges (edges f) b) u v)
    (known : w ∈ mandatory f u v) : b w = false := by
  rcases (mandatory_iff.mp known).2 with first | last | mustPass
  · simpa [first] using hu
  · simpa [last] using hv
  · apply Bool.eq_false_iff.mpr
    intro on
    apply mustPass
    apply Relation.ReflTransGen.mono _ _ _ path
    intro x y step
    obtain ⟨edge,offX,offY⟩ := false_arc.mp step
    have lacks (z : Nat) (h : b z = false) : (z == w) = false :=
      beq_eq_false_iff_ne.mpr (fun eq => by simp [eq,on] at h)
    exact false_arc.mpr ⟨edge,lacks x offX,lacks y offY⟩

def mandatoryClause (f : Form) (vs : List Nat) : Bool :=
  f.any fun r => r.all vs.contains

theorem mandatoryClause_iff {f : Form} {vs : List Nat} :
    mandatoryClause f vs = true ↔ ∃ r ∈ f,r ⊆ vs := by
  simp [mandatoryClause,List.any_eq_true,List.all_eq_true,List.subset_def]

def pairTest (f : Form) (u v : Nat) : Option Bool :=
  if !(connected (edges f) u v) then some true else
    let shared := mandatory f u v
    if mandatoryClause f shared then some true
    else if connected (induced (edges f) shared) u v then some false else none

theorem pairTest_safe {f : Form} {u v : Nat} (yes : pairTest f u v = some true)
    {b : Nat → Bool} (source : Source f b) (hu : b u = false) (hv : b v = false) :
    ¬ Walk (falseEdges (edges f) b) u v := by
  intro path
  have base : Walk (edges f) u v :=
    Relation.ReflTransGen.mono (fun _ _ h => (false_arc.mp h).1) _ _ path
  have connectedNow := (connected_exact (edges f) u v).mpr base
  by_cases found : mandatoryClause f (mandatory f u v) = true
  · obtain ⟨r,hr,sub⟩ := mandatoryClause_iff.mp found
    obtain ⟨x,hx,one⟩ := source r hr
    have zero := mandatory_false hu hv path (sub hx)
    rw [zero] at one
    contradiction
  · have no : mandatoryClause f (mandatory f u v) = false := Bool.eq_false_iff.mpr found
    cases h : connected (induced (edges f) (mandatory f u v)) u v <;> simp [pairTest,connectedNow,no,h] at yes

theorem pairTest_counterexample {f : Form} {u v : Nat} (hu : u ∈ starts f) (hv : v ∈ ends f)
    (no : pairTest f u v = some false) : ∃ b,Source f b ∧ Collision f b := by
  let shared := mandatory f u v
  have zero : mandatoryClause f shared = false := by
    cases h : connected (edges f) u v <;> cases found : mandatoryClause f shared <;>
      simp [pairTest,shared,h,found] at no ⊢
  have reach : connected (induced (edges f) shared) u v = true := by
    cases h : connected (edges f) u v <;> cases g : connected (induced (edges f) shared) u v <;>
      simp [pairTest,shared,h,show mandatoryClause f (mandatory f u v) = false from zero,g] at no ⊢
  let b (w : Nat) := !shared.contains w
  refine ⟨b,?_,?_⟩
  · exact (source_complement f shared).mpr (fun existsRow => (Bool.eq_false_iff.mp zero)
      (mandatoryClause_iff.mpr existsRow))
  · have start : u ∈ shared := mandatory_iff.mpr ⟨start_occurs hu,.inl rfl⟩
    have finish : v ∈ shared := mandatory_iff.mpr ⟨end_occurs hv,.inr (.inl rfl)⟩
    exact ⟨u,hu,v,hv,by simp [b,start],by simp [b,finish],(connected_exact _ _ _).mp reach⟩

def pairTests (f : Form) : List (Option Bool) :=
  (starts f).dedup.flatMap fun u => (ends f).dedup.map fun v => pairTest f u v

theorem mem_pairTests {f : Form} {o : Option Bool} :
    o ∈ pairTests f ↔ ∃ u ∈ starts f,∃ v ∈ ends f,pairTest f u v = o := by
  simp [pairTests,List.mem_flatMap,List.mem_map]

def checkSharing (f : Form) : Option Bool :=
  if f.contains [] then some true else
    let tests := pairTests f
    if tests.contains (some false) then some false
    else if tests.all (· == some true) then some true else none

theorem checkSharing_sound {f : Form} {answer : Bool} (h : checkSharing f = some answer) :
    answer = true ↔ Faithful f := by
  by_cases empty : [] ∈ f
  · have bit : answer = true := by simpa [checkSharing,empty,eq_comm] using h
    refine ⟨fun _ => ?_,fun _ => bit⟩
    apply (merge_faithful_iff f).mpr
    intro b source
    obtain ⟨_,bad,_⟩ := source [] empty
    exact (List.not_mem_nil bad).elim
  · by_cases negative : some false ∈ pairTests f
    · have bit : answer = false := by simpa [checkSharing,empty,negative,eq_comm] using h
      obtain ⟨u,hu,v,hv,no⟩ := mem_pairTests.mp negative
      obtain ⟨b,source,collision⟩ := pairTest_counterexample hu hv no
      have denied : ¬ Faithful f := fun good => (merge_faithful_iff f).mp good b source collision
      simp [bit,denied]
    · by_cases yes : (pairTests f).all (· == some true) = true
      · have bit : answer = true := by simpa [checkSharing,empty,negative,yes,eq_comm] using h
        refine ⟨fun _ => ?_,fun _ => bit⟩
        apply (merge_faithful_iff f).mpr
        intro b source
        rintro ⟨u,hu,v,hv,offU,offV,path⟩
        have checked := List.all_eq_true.mp yes (pairTest f u v)
          (mem_pairTests.mpr ⟨u,hu,v,hv,rfl⟩)
        exact pairTest_safe (beq_iff_eq.mp checked) source offU offV path
      · simp [checkSharing,empty,negative,yes] at h

theorem checkSharing_total_on_mandatory_paths {f : Form}
    (pathClosed : ∀ u ∈ starts f,∀ v ∈ ends f,Walk (edges f) u v →
      Walk (induced (edges f) (mandatory f u v)) u v) :
    ∃ b,checkSharing f = some b := by
  by_cases empty : [] ∈ f
  · exact ⟨true,by simp [checkSharing,empty]⟩
  · by_cases negative : some false ∈ pairTests f
    · exact ⟨false,by simp [checkSharing,empty,negative]⟩
    · refine ⟨true,?_⟩
      have all : (pairTests f).all (· == some true) = true := by
        apply List.all_eq_true.mpr
        intro b hb
        obtain ⟨u,hu,v,hv,rfl⟩ := mem_pairTests.mp hb
        have yes : pairTest f u v = some true := by
          cases base : connected (edges f) u v
          · simp [pairTest,base]
          · have short := (connected_exact _ _ _).mpr (pathClosed u hu v hv ((connected_exact _ _ _).mp base))
            cases found : mandatoryClause f (mandatory f u v)
            · exact (negative (by
                have no : pairTest f u v = some false := by simp [pairTest,base,found,short]
                exact no ▸ hb)).elim
            · simp [pairTest,base,found]
        simp [yes]
      simp [checkSharing,empty,negative,all]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge
