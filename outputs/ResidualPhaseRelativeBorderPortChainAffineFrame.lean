import ResidualPhaseRelativeBorderPortChainRowChoicesNative
import ResidualAffineClauseLearningNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.AffineFrame

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Cslib.BitString

abbrev Stamp := Support.Mask × Bool

def bitTest (s : Stamp) (w : List Bool) : Bool := wordParity (Support.retain s.1 w)==s.2

def candidates (c : Constraint Table Nat) : List Stamp :=
  (choices c.scope.length).flatMap fun m => [(m,false),(m,true)]

def laws (c : Constraint Table Nat) : List Stamp :=
  (candidates c).filter fun s => c.rel.rows.all (bitTest s)

def equation (c : Constraint Table Nat) (s : Stamp) : AffineEquation Nat :=
  ⟨Support.retain s.1 c.scope,s.2⟩

def block (c : Constraint Table Nat) : XORSAT.System := (laws c).map (equation c)

def board (f : Tables) : XORSAT.System := f.flatMap block

def recognizes (c : Constraint Table Nat) : Bool :=
  (choices c.scope.length).all fun w => !((laws c).all (fun s => bitTest s w)) || c.rel.sem w

def ready (f : Tables) : Bool := f.all recognizes

theorem mem_laws {c : Constraint Table Nat} (width : c.scope.length≤3) (s : Stamp) :
    s∈laws c ↔ s.1.length=c.scope.length ∧ ∀ w∈c.rel.rows, bitTest s w=true := by
  obtain ⟨m,b⟩ := s
  simp only [laws,List.mem_filter,List.all_eq_true,candidates,List.mem_flatMap]
  have offered : (∃ m'∈choices c.scope.length, (m,b)∈[(m',false),(m',true)]) ↔ m.length=c.scope.length := by
    constructor
    · rintro ⟨m',hm,here⟩
      have same : m=m' := by simpa using List.mem_map_of_mem (f := Prod.fst) here
      exact same.symm ▸ (choices_exact width _).mp hm
    · intro len
      refine ⟨m,(choices_exact width _).mpr len,?_⟩
      cases b <;> simp
  rw [offered]

theorem equation_test (c : Constraint Table Nat) (s : Stamp) (a : Nat → Bool) :
    (equation c s).Holds a ↔ bitTest s (c.scope.map a)=true := by
  simp [equation,AffineEquation.Holds,bitTest,Support.retain_map,wordParity_eq_sum]

theorem full_law {c : Constraint Table Nat} (width : c.scope.length≤3) (formed : c.rel.wellFormed=true)
    (arity : c.rel.arity=c.scope.length) {rhs : Bool}
    (valid : ∀ w∈c.rel.rows, wordParity w=rhs) : ⟨c.scope,rhs⟩∈block c := by
  let stamp : Stamp := (List.replicate c.scope.length true,rhs)
  have law : stamp∈laws c := by
    apply (mem_laws width stamp).mpr
    refine ⟨List.length_replicate,fun w hw => ?_⟩
    have len := (Table.wellFormed_eq_true.mp formed w hw).trans arity
    have same : Support.retain (List.replicate c.scope.length true) w=w := by
      rw [← len,Support.retain_full]
    simp [bitTest,stamp,same,valid w hw]
  have names : equation c stamp=⟨c.scope,rhs⟩ := by simp [equation,stamp,Support.retain_full]
  exact List.mem_map.mpr ⟨stamp,law,names⟩

theorem block_sound {c : Constraint Table Nat} {a : Nat → Bool} (model : c.eval Table.sem a=true) :
    (block c).Holds a := by
  intro e used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  have present := (Table.sem_eq_true.mp model).2
  exact (equation_test c s a).mpr (List.all_eq_true.mp (List.mem_filter.mp hs).2 _ present)

theorem board_sound {f : Tables} {a : Nat → Bool} (model : f.eval Table.sem a=true) :
    (board f).Holds a := by
  intro e he
  obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp he
  exact block_sound (List.all_eq_true.mp model c hc) e used

theorem block_exact {c : Constraint Table Nat} (width : c.scope.length≤3) (fit : recognizes c=true)
    (a : Nat → Bool) : (block c).Holds a ↔ c.eval Table.sem a=true := by
  refine ⟨fun model => ?_,block_sound⟩
  let w := c.scope.map a
  have succeeds : (laws c).all (fun s => bitTest s w)=true := List.all_eq_true.mpr fun s hs =>
    (equation_test c s a).mp (model (equation c s) (List.mem_map_of_mem hs))
  have listed : w∈choices c.scope.length :=
    (choices_exact width _).mpr (List.length_map _)
  have pass := List.all_eq_true.mp fit w listed
  change (!(laws c).all (fun s => bitTest s w) || c.rel.sem w)=true at pass
  change c.rel.sem w=true
  simpa only [succeeds,Bool.not_true,Bool.false_or] using pass

theorem board_exact {f : Tables} (width : ∀ c∈f, c.scope.length≤3) (fit : ready f=true)
    (a : Nat → Bool) : (board f).Holds a ↔ f.eval Table.sem a=true := by
  refine ⟨fun model => List.all_eq_true.mpr ?_,board_sound⟩
  intro c hc
  exact (block_exact (width c hc) (List.all_eq_true.mp fit c hc) a).mp
    (fun e he => model e (List.mem_flatMap.mpr ⟨c,hc,he⟩))

theorem block_length (c : Constraint Table Nat) : (block c).length≤16 := by
  simp only [block,List.length_map]
  apply (List.length_filter_le _ _).trans
  have count (xs : List Support.Mask) :
      (xs.flatMap fun m => [(m,false),(m,true)]).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm]; omega
  rw [candidates,count]
  have bound := choices_count c.scope.length
  omega

def viable (q : XORSAT.System) (p : Pins) : Bool :=
  XORSAT.solve (p.map PhaseJoin.AffineClauseLearning.pin ++ q)

theorem viable_exact (q : XORSAT.System) (p : Pins) :
    viable q p=true ↔ ∃ a : Nat → Bool, q.Holds a ∧ ∀ l∈p, a l.1=l.2 := by
  rw [viable,XORSAT.solve_eq_true_iff]
  simp only [XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_append,List.forall_mem_map,
    PhaseJoin.AffineClauseLearning.pin_exact,Literal.eval_eq_true_iff,and_comm]

def keep (q : XORSAT.System) (c : Constraint Table Nat) (word : List Bool) : Bool :=
  viable q (c.scope.zip word)

def trimTable (q : XORSAT.System) (c : Constraint Table Nat) : Constraint Table Nat :=
  ⟨⟨c.rel.arity,c.rel.rows.filter (keep q c)⟩,c.scope⟩

def trim (q : XORSAT.System) (f : Tables) : Tables := f.map (trimTable q)

private theorem zip_map (names : List Nat) (a : Nat → Bool) :
    names.zip (names.map a)=names.map (fun v => (v,a v)) := by
  induction names with
  | nil => rfl
  | cons _ tail ih => simp [ih]

theorem trim_exact {f : Tables} (formed : ∀ c∈f, c.rel.wellFormed=true) (a : Nat → Bool) :
    (trim (board f) f).eval Table.sem a=true ↔ f.eval Table.sem a=true := by
  have stays (c : Constraint Table Nat) (hc : c∈f) :
      (trimTable (board f) c).rel.wellFormed=true := by
    apply Table.wellFormed_eq_true.mpr
    intro w hw
    exact Table.wellFormed_eq_true.mp (formed c hc) w (List.mem_filter.mp hw).1
  constructor
  · intro reduced
    apply List.all_eq_true.mpr
    intro c hc
    have hit := (Table.sem_eq_true.mp (List.all_eq_true.mp reduced _ (List.mem_map_of_mem hc))).2
    exact Table.sem_eq_true.mpr ⟨formed c hc,(List.mem_filter.mp hit).1⟩
  · intro model
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    have present := (Table.sem_eq_true.mp (List.all_eq_true.mp model c hc)).2
    refine Table.sem_eq_true.mpr ⟨stays c hc,List.mem_filter.mpr ⟨present,?_⟩⟩
    change viable (board f) (c.scope.zip (c.scope.map a))=true
    rw [zip_map]
    apply (viable_exact _ _).mpr
    refine ⟨a,board_sound model,fun l used => ?_⟩
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    rfl

def screen (f : Tables) : Option Bool :=
  if XORSAT.solve (board f) then if ready f then some true else none else some false

theorem screen_sound {f : Tables} (width : ∀ c∈f, c.scope.length≤3) {b : Bool}
    (answer : screen f=some b) : b=true ↔ f.Satisfiable Table.sem := by
  unfold screen at answer
  split at answer
  · rename_i live
    split at answer
    · rename_i fit
      obtain rfl := Option.some.inj answer
      obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp live
      exact ⟨fun _ => ⟨a,(board_exact width fit a).mp ha⟩,fun _ => rfl⟩
    · simp at answer
  · rename_i dead
    obtain rfl := Option.some.inj answer
    exact ⟨by simp,fun ⟨a,ha⟩ => (dead ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board_sound ha⟩)).elim⟩

def direct (f : Tables) : Option Bool :=
  let q := board f
  if XORSAT.solve q then
    if ready f then some true else screen (trim q f)
  else some false

theorem direct_rejects_board {f : Tables} (dead : XORSAT.solve (board f)=false) :
    direct f=some false := by simp [direct,dead]

theorem direct_accepts_board {f : Tables} (live : XORSAT.solve (board f)=true) (fit : ready f=true) :
    direct f=some true := by simp [direct,live,fit]

theorem direct_sound {f : Tables} (width : ∀ c∈f, c.scope.length≤3) (formed : ∀ c∈f, c.rel.wellFormed=true)
    {b : Bool} (answer : direct f=some b) : b=true ↔ f.Satisfiable Table.sem := by
  unfold direct at answer
  dsimp only at answer
  split at answer
  · rename_i live
    split at answer
    · rename_i fit
      obtain rfl := Option.some.inj answer
      obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp live
      exact ⟨fun _ => ⟨a,(board_exact width fit a).mp ha⟩,fun _ => rfl⟩
    · have trims : ∀ c∈trim (board f) f, c.scope.length≤3 := by
        intro c hc
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        exact width d hd
      exact (screen_sound trims answer).trans (exists_congr (trim_exact formed))
  · rename_i dead
    obtain rfl := Option.some.inj answer
    exact ⟨by simp,fun ⟨a,ha⟩ => (dead ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board_sound ha⟩)).elim⟩

theorem direct_ready_after_trim {f : Tables} (fit : ready (trim (board f) f)=true) :
    ∃ b, direct f=some b := by
  unfold direct
  dsimp only
  split
  · split
    · exact ⟨true,rfl⟩
    · unfold screen
      split
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  · exact ⟨false,rfl⟩

def solve (net : Network) : Option Bool :=
  if narrow net then
    match direct (BinaryExact.unlifted net) with
    | some b => some b
    | none => RowPair.solve net
  else none

private theorem unlifted_shape {net : Network} (thin : narrow net=true) :
    ∀ c∈BinaryExact.unlifted net, c.scope.length≤3 ∧ c.rel.wellFormed=true := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hd
  have width := (narrow_iff net).mp thin gs used
  exact ⟨(Support.reduce_scope _).length_le.trans width,Support.reduce_formed width⟩

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) : b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    cases hit : direct (BinaryExact.unlifted net) with
    | none => exact RowPair.solve_sound (by simpa [hit] using answer)
    | some v =>
      have h : direct (BinaryExact.unlifted net)=some b := hit.trans (by simpa [hit] using answer)
      exact (direct_sound (fun c hc => (unlifted_shape thin c hc).1)
        (fun c hc => (unlifted_shape thin c hc).2) h).trans (BinaryExact.unlifted_exact thin)
  · simp at answer

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.AffineFrame
