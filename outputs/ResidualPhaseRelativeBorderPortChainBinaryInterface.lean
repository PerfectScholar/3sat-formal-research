import ResidualPhaseRelativeBorderPortChainBinaryExactNative
import ResidualPhaseSubclauseNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryInterface

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open ProjectedPins (Binary shadow shadow_binary shadow_sound viable viable_exact)
open ConsequenceClosure (signedNames)

def exterior (q : CNF Nat) (names : List Nat) : CNF Nat :=
  PhaseSubclause.table (signedNames names) q

theorem exterior_binary {q : CNF Nat} (binary : Binary q) (names : List Nat) :
    Binary (exterior q names) := fun _ h => ((PhaseSubclause.table_spec binary).mp h).1

theorem exterior_names {q : CNF Nat} (binary : Binary q) (names : List Nat) :
    (exterior q names).vars ⊆ names := by
  intro v used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  exact ConsequenceClosure.signedNames_mem.mp (((PhaseSubclause.table_spec binary).mp hr).2.1 hb)

theorem exterior_length (q : CNF Nat) (names : List Nat) :
    (exterior q names).length≤1+2*names.length+4*names.length^2 := by
  have signed (xs : List Nat) : (signedNames xs).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons _ tail ih => simp [signedNames,Nat.mul_succ]; omega
  unfold exterior PhaseSubclause.table
  apply (List.length_filter_le _ _).trans
  rw [ConsequenceClosure.length_shortWords_succ,ConsequenceClosure.length_shortWords_succ,signed]
  change 1+2*names.length*(1+2*names.length*1)≤_
  ring_nf
  exact le_rfl

theorem exterior_exact {q : CNF Nat} (binary : Binary q) (names : List Nat) (a : Nat → Bool) :
    (exterior q names).eval a=true ↔
      ∃ b : Nat → Bool, q.eval b=true ∧ ∀ v∈names, b v=a v := by
  constructor
  · intro summary
    let r : Clause Nat := names.map fun v => (v,!a v)
    have misses (l : Literal Nat) (hl : l∈r) : a l.1≠l.2 := by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      change a v≠ !a v
      cases a v <;> decide
    have tests (c : Clause Nat) (width : c.length≤2) (sub : c⊆r) :
        BinarySubclause.CanFalsify q c := by
      by_contra h
      have law : BinarySubclause.Entails q c := by
        intro b model
        cases pass : c.eval b
        · exact (h ⟨b,model,pass⟩).elim
        · rfl
      have inside (l : Literal Nat) (hl : l∈c) : l∈signedNames names := by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (sub hl)
        exact ConsequenceClosure.signedNames_mem.mpr hv
      have row : c∈exterior q names :=
        (PhaseSubclause.table_spec binary).mpr ⟨width,inside,law⟩
      obtain ⟨l,hl,pass⟩ := (Clause.eval_eq_true_iff _ _).mp
        ((CNF.eval_eq_true_iff _ _).mp summary c row)
      exact misses l (sub hl) pass
    obtain ⟨b,model,apart⟩ := BinarySubclause.falsify_of_pairs q binary r tests
    refine ⟨b,model,fun v hv => ?_⟩
    by_contra bad
    have opposite : b v= !a v := by cases hb : b v <;> cases ha : a v <;> simp [hb,ha] at bad ⊢
    have present : (v,!a v)∈r := List.mem_map_of_mem hv
    have yes := (Clause.eval_eq_true_iff _ _).mpr ⟨_,present,opposite⟩
    simp [apart] at yes
  · rintro ⟨b,model,same⟩
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro c inside
    have ⟨_,scope,closed⟩ := (PhaseSubclause.table_spec binary).mp inside
    obtain ⟨l,hl,pass⟩ := (Clause.eval_eq_true_iff _ _).mp (closed b model)
    have known : l.1∈names := ConsequenceClosure.signedNames_mem.mp (scope hl)
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,(same l.1 known).symm.trans pass⟩

def hard (f : Tables) : Tables := f.filter (fun c => !BinaryExact.exactTable c)

def interface (f : Tables) : List Nat := (hard f).varCNF.distinctVars

def scopeCovered (r : Tables) (names : List Nat) : Prop :=
  ∀ c∈r, ∀ v∈c.scope, v∈names

theorem interface_covers (f : Tables) : scopeCovered (hard f) (interface f) := by
  intro c hc v hv
  apply CNF.mem_distinctVars.mpr
  rw [CSP.vars_varCNF]
  exact List.mem_flatMap.mpr ⟨c,hc,hv⟩

theorem hard_exact {f : Tables} (width : ∀ c∈f, c.scope.length≤3) (a : Nat → Bool) :
    f.eval Table.sem a=true ↔ (shadow f).eval a=true ∧ (hard f).eval Table.sem a=true := by
  constructor
  · intro h
    exact ⟨shadow_sound h,List.all_eq_true.mpr fun c hc => List.all_eq_true.mp h c (List.mem_filter.mp hc).1⟩
  · rintro ⟨model,rest⟩
    apply List.all_eq_true.mpr
    intro c hc
    cases fit : BinaryExact.exactTable c
    · exact List.all_eq_true.mp rest c (List.mem_filter.mpr ⟨hc,by simp [fit]⟩)
    · exact (BinaryExact.exactTable_iff (width c hc)).mp fit _ (List.length_map _)
        (BinaryExact.shadow_compatible model hc)

def boundary (f : Tables) : CNF Nat := exterior (shadow f) (interface f)

theorem boundary_names (f : Tables) : (boundary f).vars ⊆ interface f :=
  exterior_names (shadow_binary f) _

theorem boundary_length (f : Tables) :
    (boundary f).length≤1+2*(interface f).length+4*(interface f).length^2 :=
  exterior_length _ _

theorem boundary_exact {f : Tables} (width : ∀ c∈f, c.scope.length≤3) :
    f.Satisfiable Table.sem ↔ ∃ a : Nat → Bool, (boundary f).eval a=true ∧ (hard f).eval Table.sem a=true := by
  have exactProjection := exterior_exact (shadow_binary f) (interface f)
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨binary,residue⟩ := (hard_exact width a).mp ha
    exact ⟨a,(exactProjection a).mpr ⟨a,binary,fun _ _ => rfl⟩,residue⟩
  · rintro ⟨a,summary,residue⟩
    obtain ⟨b,frame,agrees⟩ := (exactProjection a).mp summary
    refine ⟨b,(hard_exact width b).mpr ⟨frame,List.all_eq_true.mpr ?_⟩⟩
    intro c hc
    have eq := Constraint.eval_congr (c := c) (sem := Table.sem)
      (fun v hv => agrees v (interface_covers f c hc v hv))
    exact eq.trans (List.all_eq_true.mp residue c hc)

def trimRow (q : CNF Nat) (c : Constraint Table Nat) (w : List Bool) : Bool :=
  viable q (c.scope.zip w)

def trimTable (q : CNF Nat) (c : Constraint Table Nat) : Constraint Table Nat :=
  ⟨⟨c.rel.arity,c.rel.rows.filter (trimRow q c)⟩,c.scope⟩

def trim (q : CNF Nat) (r : Tables) : Tables := r.map (trimTable q)

private theorem zip_assignment (names : List Nat) (a : Nat → Bool) :
    names.zip (names.map a)=names.map (fun v => (v,a v)) := by
  induction names with
  | nil => rfl
  | cons v tail ih => simp [ih]

theorem trim_point {q : CNF Nat} (binary : Binary q) {a : Nat → Bool} (model : q.eval a=true)
    {r : Tables} (formed : ∀ c∈r, c.rel.wellFormed=true) :
    (trim q r).eval Table.sem a=true ↔ r.eval Table.sem a=true := by
  have stays (c : Constraint Table Nat) (hc : c∈r) :
      (trimTable q c).rel.wellFormed=true := by
    apply Table.wellFormed_eq_true.mpr
    intro w hw
    exact Table.wellFormed_eq_true.mp (formed c hc) w (List.mem_filter.mp hw).1
  have retainWord (c : Constraint Table Nat) : trimRow q c (c.scope.map a)=true := by
    rw [trimRow,zip_assignment]
    apply (viable_exact binary _).mpr
    refine ⟨a,model,fun l hl => ?_⟩
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rfl
  simp only [trim,CSP.eval,List.all_eq_true,List.forall_mem_map]
  apply forall₂_congr
  intro c hc
  change (trimTable q c).rel.sem (c.scope.map a)=true ↔ c.rel.sem (c.scope.map a)=true
  rw [Table.sem_eq_true,Table.sem_eq_true,stays c hc,formed c hc]
  simp only [true_and,eq_self]
  exact List.mem_filter.trans (and_iff_left (retainWord c))

abbrev Prepared := CNF Nat × Tables

def prepare (f : Tables) : Prepared :=
  let q := boundary f
  (q,trim q (hard f))

def FeasiblePrepared (p : Prepared) : Prop := ∃ a : Nat → Bool, p.1.eval a=true ∧ p.2.eval Table.sem a=true

theorem prepare_binary (f : Tables) : Binary (prepare f).1 :=
  exterior_binary (shadow_binary f) _

theorem prepare_width {f : Tables} (width : ∀ c∈f, c.scope.length≤3) :
    ∀ c∈(prepare f).2, c.scope.length≤3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact width d (List.mem_filter.mp hd).1

theorem prepare_exact {f : Tables} (width : ∀ c∈f, c.scope.length≤3) (formed : ∀ c∈f, c.rel.wellFormed=true) :
    FeasiblePrepared (prepare f) ↔ f.Satisfiable Table.sem := by
  rw [boundary_exact width]
  apply exists_congr
  intro a
  apply and_congr_right
  intro model
  exact trim_point (exterior_binary (shadow_binary f) _) model (fun c hc => formed c (List.mem_filter.mp hc).1)

def screen (p : Prepared) : Option Bool :=
  if hasEmpty p.2 then some false
  else if !TwoSAT.solve (p.1 ++ shadow p.2) then some false
  else if BinaryExact.ready p.2 then some true else none

theorem screen_sound {p : Prepared} (binary : Binary p.1) (width : ∀ c∈p.2, c.scope.length≤3)
    {b : Bool} (answer : screen p=some b) : b=true ↔ FeasiblePrepared p := by
  have joinedWidth : ∀ c∈p.1++shadow p.2, c.length≤2 :=
    fun c hc => (List.mem_append.mp hc).elim (binary c) (shadow_binary p.2 c)
  have joined : TwoSAT.solve (p.1++shadow p.2)=true ↔ (p.1++shadow p.2).Satisfiable :=
    (TwoSAT.solve_eq_true_iff _).trans (and_iff_right joinedWidth)
  unfold screen at answer
  split at answer
  · rename_i empty
    obtain rfl := Option.some.inj answer
    refine ⟨by simp,fun ⟨a,_,model⟩ => ?_⟩
    obtain ⟨c,hc,zero⟩ := List.any_eq_true.mp empty
    have kept := (Table.sem_eq_true.mp (List.all_eq_true.mp model c hc)).2
    have nil : c.rel.rows=[] := by simpa using zero
    simp [nil] at kept
  · split at answer
    · rename_i fails
      obtain rfl := Option.some.inj answer
      refine ⟨by simp,fun ⟨a,frame,model⟩ => ?_⟩
      have yes := joined.mpr ⟨a,by simp [frame,shadow_sound model]⟩
      simp [yes] at fails
    · rename_i passes
      split at answer
      · rename_i fit
        obtain rfl := Option.some.inj answer
        have yes : TwoSAT.solve (p.1++shadow p.2)=true := by simpa using passes
        obtain ⟨a,model⟩ := joined.mp yes
        have both : p.1.eval a=true ∧ (shadow p.2).eval a=true := by
          simpa only [CNF.eval_append,Bool.and_eq_true] using model
        exact ⟨fun _ => ⟨a,both.1,(BinaryExact.shadow_exact width fit a).mp both.2⟩,fun _ => rfl⟩
      · simp at answer

theorem screen_ready {p : Prepared} (fit : BinaryExact.ready p.2=true) : ∃ b, screen p=some b := by
  unfold screen
  split
  · exact ⟨false,rfl⟩
  · split
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

def direct (f : Tables) : Option Bool := screen (prepare f)

theorem direct_sound {f : Tables} (width : ∀ c∈f, c.scope.length≤3) (formed : ∀ c∈f, c.rel.wellFormed=true)
    {b : Bool} (answer : direct f=some b) : b=true ↔ f.Satisfiable Table.sem :=
  (screen_sound (prepare_binary _) (prepare_width width) answer).trans (prepare_exact width formed)

def onMiss (f : Tables) : Option Bool := (direct f).elim (BinaryExact.fallback f) some

def decideTables (f : Tables) : Option Bool := (BinaryExact.direct f).elim (onMiss f) some

def solve (net : Network) : Option Bool :=
  if narrow net then decideTables (BinaryExact.unlifted net) else none

private theorem unliftedShape {net : Network} (thin : narrow net=true) :
    ∀ c∈BinaryExact.unlifted net, c.scope.length≤3 ∧ c.rel.wellFormed=true := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨region,h,rfl⟩ := List.mem_map.mp hd
  have width := (narrow_iff net).mp thin region h
  exact ⟨(Support.reduce_scope _).length_le.trans width,Support.reduce_formed width⟩

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) : b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    cases prior : BinaryExact.direct (BinaryExact.unlifted net) with
    | some val =>
      have found : BinaryExact.direct (BinaryExact.unlifted net)=some b :=
        prior.trans (by simpa [decideTables,prior] using answer)
      exact (BinaryExact.direct_sound (fun c hc => (unliftedShape thin c hc).1) found).trans
        (BinaryExact.unlifted_exact thin)
    | none =>
      cases mid : direct (BinaryExact.unlifted net) with
      | some val =>
        have found : direct (BinaryExact.unlifted net)=some b :=
          mid.trans (by simpa [decideTables,onMiss,prior,mid] using answer)
        exact (direct_sound (fun c hc => (unliftedShape thin c hc).1)
          (fun c hc => (unliftedShape thin c hc).2) found).trans (BinaryExact.unlifted_exact thin)
      | none =>
        apply ProjectedPins.solve_sound
        rw [← BinaryExact.fallback_unlifted thin]
        simpa [decideTables,onMiss,prior,mid] using answer
  · simp at answer

theorem solve_complete {net : Network} (thin : narrow net=true)
    (fit : BinaryExact.ready (prepare (BinaryExact.unlifted net)).2=true) :
    ∃ b, solve net=some b := by
  cases prior : BinaryExact.direct (BinaryExact.unlifted net) with
  | some b => exact ⟨b,by simp [solve,thin,decideTables,prior]⟩
  | none =>
    obtain ⟨b,hit⟩ := screen_ready fit
    have eq : direct (BinaryExact.unlifted net)=some b := hit
    exact ⟨b,by simp [solve,thin,decideTables,onMiss,prior,eq]⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryInterface
