import ResidualPhaseRelativeBorderPortChainProjectedBranchNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryExact

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open ProjectedPins (Place seen localShadow shadow shadow_binary shadow_sound)

def pairSeen (c : Constraint Table Nat) (w : List Bool) (i j : Place) : Bool :=
  seen c i j (w.getD i.2 false,w.getD j.2 false)

def compatible (c : Constraint Table Nat) (w : List Bool) : Bool :=
  c.scope.zipIdx.all fun i => c.scope.zipIdx.all (pairSeen c w i)

def exactTable (c : Constraint Table Nat) : Bool :=
  (choices c.scope.length).all fun w => !compatible c w || c.rel.sem w

def ready (f : Tables) : Bool := f.all exactTable

theorem exactTable_iff {c : Constraint Table Nat} (width : c.scope.length≤3) :
    exactTable c=true ↔
      ∀ w : List Bool, w.length=c.scope.length → compatible c w=true → c.rel.sem w=true := by
  unfold exactTable
  rw [List.all_eq_true]
  constructor
  · intro h w hw pair
    simpa [pair] using h w ((choices_exact width w).mpr hw)
  · intro h w hw
    cases pair : compatible c w
    · simp
    · simp [h w ((choices_exact width w).mp hw) pair]

private theorem mapped_bit (ns : List Nat) (a : Nat → Bool) {p : Place} (pin : p∈ns.zipIdx) :
    (ns.map a).getD p.2 false=a p.1 := by
  obtain ⟨v,i⟩ := p
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp pin)
  rw [List.getD_eq_getElem _ _ (by simpa using bound),List.getElem_map]

theorem shadow_compatible {f : Tables} {a : Nat → Bool} (model : (shadow f).eval a=true)
    {c : Constraint Table Nat} (used : c∈f) : compatible c (c.scope.map a)=true := by
  unfold compatible
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  unfold pairSeen
  rw [mapped_bit _ a hi,mapped_bit _ a hj]
  cases result : seen c i j (a i.1,a j.1)
  · have included := ProjectedPins.mentions_exclusion used hi hj (a i.1,a j.1) result
    have holds := (CNF.eval_eq_true_iff _ _).mp model _ included
    have flip (b : Bool) : (b == !b)=false := by cases b <;> decide
    simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval_mk,flip,Bool.or_false] at holds
    contradiction
  · rfl

theorem shadow_exact {f : Tables} (width : ∀ c∈f, c.scope.length≤3) (fit : ready f=true)
    (a : Nat → Bool) : (shadow f).eval a=true ↔ f.eval Table.sem a=true := by
  refine ⟨fun h => List.all_eq_true.mpr ?_,shadow_sound⟩
  intro c hc
  exact (exactTable_iff (width c hc)).mp (List.all_eq_true.mp fit c hc) _
    (List.length_map _) (shadow_compatible h hc)

private theorem hasEmpty_unsat {f : Tables} (empty : hasEmpty f=true) : ¬ f.Satisfiable Table.sem := by
  obtain ⟨c,hc,zero⟩ := List.any_eq_true.mp empty
  rintro ⟨a,model⟩
  have kept := (Table.sem_eq_true.mp (List.all_eq_true.mp model c hc)).2
  have nil : c.rel.rows=[] := by simpa using zero
  simp [nil] at kept

def direct (f : Tables) : Option Bool :=
  if hasEmpty f then some false
  else if !TwoSAT.solve (shadow f) then some false
  else if ready f then some true else none

private theorem shadow_test (f : Tables) :
    TwoSAT.solve (shadow f)=true ↔ (shadow f).Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff, and_iff_right (shadow_binary f)]

theorem direct_sound {f : Tables} (width : ∀ c∈f, c.scope.length≤3) {b : Bool}
    (result : direct f=some b) : b=true ↔ f.Satisfiable Table.sem := by
  unfold direct at result
  split at result
  · rename_i empty
    obtain rfl := Option.some.inj result
    simp [hasEmpty_unsat empty]
  · split at result
    · rename_i fails
      obtain rfl := Option.some.inj result
      refine ⟨by simp,fun ⟨a,ha⟩ => ?_⟩
      have yes := (shadow_test f).mpr ⟨a,shadow_sound ha⟩
      simp [yes] at fails
    · rename_i passes
      split at result
      · rename_i fit
        obtain rfl := Option.some.inj result
        have hit : TwoSAT.solve (shadow f)=true := by simpa using passes
        obtain ⟨a,ha⟩ := (shadow_test f).mp hit
        exact ⟨fun _ => ⟨a,(shadow_exact width fit a).mp ha⟩,fun _ => rfl⟩
      · simp at result

theorem direct_ready {f : Tables} (fit : ready f=true) : ∃ b, direct f=some b := by
  unfold direct
  split
  · exact ⟨false,rfl⟩
  · split
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem direct_rejects_relaxation {f : Tables} (no : TwoSAT.solve (shadow f)=false) :
    direct f=some false := by
  by_cases empty : hasEmpty f=true <;> simp [direct,empty,no]

def unlifted (net : Network) : Tables := Support.normalize (tables net)

private theorem unlifted_width {net : Network} (thin : narrow net=true) :
    ∀ c∈unlifted net, c.scope.length≤3 := by
  intro c used
  obtain ⟨raw,rawUsed,rfl⟩ := List.mem_map.mp used
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp rawUsed
  exact (Support.reduce_scope _).length_le.trans ((narrow_iff net).mp thin g hg)

theorem unlifted_exact {net : Network} (thin : narrow net=true) :
    (unlifted net).Satisfiable Table.sem ↔ Feasible net := by
  have width := (narrow_iff net).mp thin
  have tableWidth (c : Constraint Table Nat) (hc : c∈tables net) : c.scope.length≤3 := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
    exact width g hg
  exact (Support.normalize_sat tableWidth).trans (tables_exact width)

def fallback (f : Tables) : Option Bool :=
  let lifted := ParityLift.lift f
  if capCheck lifted then ProjectedPins.runParts lifted else none

def decideTables (f : Tables) : Option Bool :=
  match direct f with
  | some b => some b
  | none => fallback f

def solve (net : Network) : Option Bool :=
  if narrow net then decideTables (unlifted net) else none

theorem fallback_unlifted {net : Network} (thin : narrow net=true) :
    fallback (unlifted net)=ProjectedPins.solve net := by
  simp only [ProjectedPins.solve,thin,ite_true,fallback,Support.prepared,unlifted]
  rfl

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) :
    b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    cases hit : direct (unlifted net) with
    | none =>
      have viaFallback : fallback (unlifted net)=some b := by simpa [decideTables,hit] using answer
      exact ProjectedPins.solve_sound ((fallback_unlifted thin).symm.trans viaFallback)
    | some value =>
      have h : value=b := by simpa [decideTables,hit] using answer
      exact (direct_sound (unlifted_width thin) (hit.trans (congrArg some h))).trans (unlifted_exact thin)
  · simp at answer

theorem solve_complete_binary {net : Network} (thin : narrow net=true) (fit : ready (unlifted net)=true) :
    ∃ b, solve net=some b := by
  obtain ⟨b,result⟩ := direct_ready fit
  exact ⟨b,by simp [solve,decideTables,thin,result]⟩

theorem solve_preserves_coverage {net : Network} (thin : narrow net=true)
    (old : ∃ b, ProjectedPins.solve net=some b) : ∃ b, solve net=some b := by
  cases hit : direct (unlifted net) with
  | none =>
    obtain ⟨b,hb⟩ := old
    exact ⟨b,by simp [solve,decideTables,thin,hit,fallback_unlifted thin,hb]⟩
  | some b => exact ⟨b,by simp [solve,decideTables,thin,hit]⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryExact
