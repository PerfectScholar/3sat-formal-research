import ResidualPhaseRelativeBorderPortChainExchangeBranch
import CslibFrontier.Foundations.Data.BitString.Enumeration

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString Cslib.Complexity
open Cslib.Complexity.CSP.EdgeSolver (checkConstraint checkConstraint_sound checkModel_eq_true decideSAT)

structure Shape (f : Tables) : Prop where
  formed : ∀ c∈f, c.rel.wellFormed=true
  arity : ∀ c∈f, c.rel.arity=c.scope.length
  widths : ∀ c∈f, c.scope.length≤4
  distinct : ∀ c∈f, c.scope.Nodup
  uses : ∀ v, f.vars.count v≤2
  parity : ∀ c∈f, ∀ x∈Allowed c, parityOn Finset.univ x=false
  scopes : ∀ c∈f, c.scope≠[]

theorem condition_complete (f : Tables) (shape : Shape f) (pins : Pins)
    (cover : ∀ c∈f, c.rel.rows≠[] → checkConstraint c=false → ∃ p∈pins, p.1∈c.scope) :
    ∃ b, solveTables (condition pins f)=some b := by
  let g := condition pins f
  change ∃ b, solveTables g=some b
  by_cases empty : hasEmpty g=true
  · exact ⟨false,by simp [solveTables,empty]⟩
  · have edge : EdgeInstance (double g) := by
      apply double_edge
      · intro d hd
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
        exact shape.distinct c hc
      · intro v
        change ((condition pins f).vars.count v)≤2
        rw [condition_vars]
        exact shape.uses v
    have model := double_even g (fun d hd => by
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      have rows : (restrict pins c).rel.rows≠[] := by
        intro nil
        have none : (restrict pins c).rel.rows.isEmpty=true := by rw [nil]; rfl
        exact empty (List.any_eq_true.mpr ⟨restrict pins c,hd,none⟩)
      have sourceRows : c.rel.rows≠[] := by
        intro nil
        exact rows (by simp [nil])
      have formed := shape.formed c hc
      have present := allowed_present _ (restrict_formed pins c formed) (shape.arity c hc) rows
      cases test : checkConstraint c with
      | false =>
        exact restrict_repairs pins c formed (shape.widths c hc) (shape.parity c hc)
          (cover c hc sourceRows test) present
      | true =>
        exact restrict_exchange pins c formed (checkConstraint_sound c test) present)
    exact ⟨decideSAT (double g),by simp [solveTables,empty,(checkModel_eq_true _).mpr ⟨edge,model⟩]⟩

def capCheck (f : Tables) : Bool := f.vars.all fun v => decide (f.vars.count v≤2)

theorem capCheck_iff (f : Tables) : capCheck f=true ↔ ∀ v, f.vars.count v≤2 := by
  simp only [capCheck,List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun h v => ?_,fun h v _ => h v⟩
  by_cases present : v∈f.vars
  · exact h _ present
  · simp [List.count_eq_zero.mpr present]

theorem lift_shape_of_tables (f : Tables) (formed : ∀ c∈f, c.rel.wellFormed=true)
    (arity : ∀ c∈f, c.rel.arity=c.scope.length) (width : ∀ c∈f, c.scope.length≤3)
    (distinct : ∀ c∈f, c.scope.Nodup) (cap : capCheck (ParityLift.lift f)=true) :
    Shape (ParityLift.lift f) := by
  have localShape : ∀ d∈ParityLift.lift f,
      d.rel.wellFormed=true ∧ d.rel.arity=d.scope.length ∧ d.scope.length≤4 ∧
      (∀ x∈Allowed d, parityOn Finset.univ x=false) ∧ d.scope≠[] := by
    intro d hd
    obtain ⟨⟨c,i⟩,indexed,rfl⟩ := List.mem_map.mp hd
    have used := List.fst_mem_of_mem_zipIdx indexed
    refine ⟨(ParityLift.relation_formed _).mpr (formed c used),?_,?_,
      fun _ hx => ParityLift.constraint_even _ hx,?_⟩
    · rw [ParityLift.constraint_width]
      exact congrArg (· + 1) (arity c used)
    · rw [ParityLift.constraint_width]
      exact Nat.succ_le_succ (width c used)
    · intro nil
      have sz := ParityLift.constraint_width (c,i)
      rw [nil] at sz
      simp at sz
  exact ⟨fun d hd => (localShape d hd).1,fun d hd => (localShape d hd).2.1,
    fun d hd => (localShape d hd).2.2.1,ParityLift.lift_scope_nodup _ distinct,
    (capCheck_iff _).mp cap,fun d hd => (localShape d hd).2.2.2.1,
    fun d hd => (localShape d hd).2.2.2.2⟩

theorem lift_shape (net : Network) (width : ∀ gs∈net, (scope gs).length≤3)
    (cap : capCheck (ParityLift.lift (tables net))=true) : Shape (ParityLift.lift (tables net)) := by
  apply lift_shape_of_tables _ _ _ _ (tables_scope_nodup net) cap
  · intro c hc
    obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hc
    apply Table.wellFormed_eq_true.mpr
    intro r hr
    exact (choices_exact (width gs used) r).mp (List.mem_filter.mp hr).1
  · intro c hc
    obtain ⟨gs,_,rfl⟩ := List.mem_map.mp hc
    rfl
  · intro c hc
    obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hc
    exact width gs used

abbrev Prepared := Tables × List Nat

def prepare (net : Network) : Prepared :=
  let f := ParityLift.lift (tables net)
  (f,selected f)

def within (p : Prepared) : Bool := decide (2^p.2.length≤p.1.length+1)

def searchWidth (p : Prepared) : Nat := if within p then p.2.length else 0

def probe (p : Prepared × List Bool) : Bool :=
  (solveTables (condition (p.1.2.zip p.2) p.1.1)).getD false

def search (p : Prepared) : Bool :=
  (enumList (searchWidth p)).any fun w => probe (p,w)

theorem branch_count (p : Prepared) (budget : within p=true) :
    (enumList (searchWidth p)).length=2^p.2.length ∧ (enumList (searchWidth p)).length≤p.1.length+1 := by
  have cap : 2^p.2.length≤p.1.length+1 := of_decide_eq_true budget
  simp [searchWidth,budget,cap]

theorem probe_sound (p : Prepared) (shape : Shape p.1) (w : List Bool)
    (yes : probe (p,w)=true) : p.1.Satisfiable Table.sem := by
  cases result : solveTables (condition (p.2.zip w) p.1) with
  | none => simp [probe,result] at yes
  | some b =>
    have hb : b=true := by simpa [probe,result] using yes
    obtain ⟨a,model⟩ := (solveTables_sound result).mp hb
    exact ⟨a,((condition_eval _ _ shape.formed _).mp model).1⟩

private theorem zip_for_assignment (names : List Nat) (a : Nat → Bool) :
    names.zip (names.map a)=names.map (fun v => (v,a v)) := by
  induction names with
  | nil => rfl
  | cons v tail ih => simp [ih]

theorem search_exact (f : Tables) (shape : Shape f)
    (budget : within (f,selected f)=true) :
    search (f,selected f)=true ↔ f.Satisfiable Table.sem := by
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨w,_,yes⟩
    exact probe_sound (f,selected f) shape w yes
  · rintro ⟨a,model⟩
    let names := selected f
    let w := names.map a
    let pins := names.zip w
    have cover (c : Constraint Table Nat) (used : c∈f) (nonempty : c.rel.rows≠[])
        (rejected : checkConstraint c=false) : ∃ q∈pins, q.1∈c.scope := by
      obtain ⟨v,inScope,inNames⟩ := selected_cover f shape.scopes used nonempty rejected
      exact ⟨(v,a v),by simpa only [pins,w,zip_for_assignment] using
        List.mem_map_of_mem (f := fun z => (z,a z)) inNames,inScope⟩
    have acceptsPins (v : Nat) : permits pins v (a v)=true := by
      apply (permits_iff ..).mpr
      intro p hp eq
      change p∈names.zip (names.map a) at hp
      rw [zip_for_assignment] at hp
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp hp
      exact congrArg a eq.symm
    have kept := (condition_eval pins f shape.formed a).mpr ⟨model,fun v _ => acceptsPins v⟩
    obtain ⟨b,hb⟩ := condition_complete f shape pins cover
    have yes := (solveTables_sound hb).mpr ⟨a,kept⟩
    refine ⟨w,mem_enumList.mpr ?_,?_⟩
    · simp [w,names,searchWidth,budget]
    · change (solveTables (condition pins f)).getD false=true
      simp [hb,yes]

def solve (net : Network) : Option Bool :=
  if narrow net then
    let p := prepare net
    if capCheck p.1 && within p then some (search p) else none
  else none

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) : b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  swap
  · simp at answer
  rename_i thin
  dsimp only at answer
  split at answer
  swap
  · simp at answer
  rename_i ready
  simp only [Bool.and_eq_true] at ready
  obtain rfl := Option.some.inj answer
  have width := (narrow_iff _).mp thin
  exact (search_exact _ (lift_shape net width ready.1) ready.2).trans
    ((ParityLift.lift_exact _).trans (tables_exact width))

theorem solve_complete {net : Network} (valid : Valid net) (budget : within (prepare net)=true) :
    ∃ b, solve net=some b := by
  have thin := (narrow_iff _).mpr (fun gs used => by rw [scope_length]; exact (valid.1 gs used).2.1)
  have cap : capCheck (prepare net).1=true := (capCheck_iff _).mpr (fun v =>
    ParityLift.lift_count_le _ (fun w => by rw [tables_count]; exact valid.2 w) v)
  exact ⟨search (prepare net),by simp [solve,thin,cap,budget]⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
