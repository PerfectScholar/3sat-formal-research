import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionMixedRun

/-! Materialize every reachable state as finite lists, without keeping earlier states in values. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)

structure StateCodec (machine : StageMachine) where
  Record : Type
  eqRecord : DecidableEq Record
  encode : (done : Finset Nat) → machine.State done → Record
  decode : (done : Finset Nat) → Record → machine.State done
  decode_encode : ∀ done, Function.LeftInverse (decode done) (encode done)

def recordMachine {machine : StageMachine} (codec : StateCodec machine) : StageMachine where
  State := fun _ => codec.Record
  state := fun done a => codec.encode done (machine.state done a)
  good := machine.good
  decideEqual := fun _ => codec.eqRecord
  advance := fun done record x bit =>
    (machine.advance done (codec.decode done record) x bit).map (codec.encode (insert x done))

theorem recordMachine_correct {machine : StageMachine} (codec : StateCodec machine)
    (correct : StageCorrect machine) : StageCorrect (recordMachine codec) := by
  refine ⟨correct.monotone,?_⟩
  intro done a x bit out fresh good
  change codec.Record at out
  change (machine.advance done (codec.decode done (codec.encode done (machine.state done a))) x bit).map
      (codec.encode (insert x done)) = some out ↔
    machine.good (insert x done) (Function.update a x bit) ∧
      codec.encode (insert x done) (machine.state (insert x done) (Function.update a x bit)) = out
  rw [codec.decode_encode done _,Option.map_eq_some_iff]
  constructor
  · rintro ⟨s,step,encoded⟩
    obtain ⟨next,eq⟩ := (correct.advance_exact done a x bit s fresh good).mp step
    refine ⟨next,?_⟩
    rw [eq]
    exact encoded
  · rintro ⟨next,encoded⟩
    exact ⟨_,(correct.advance_exact done a x bit _ fresh good).mpr ⟨next,rfl⟩,encoded⟩

theorem recordTable_exact {machine : StageMachine} (codec : StateCodec machine)
    {done : Finset Nat} {table : List (machine.State done)} (reached : ReachableTable machine done table) :
    ReachableTable (recordMachine codec) done (table.map (codec.encode done)) := by
  intro r
  constructor
  · intro used
    obtain ⟨s,seen,packed⟩ := List.mem_map.mp used
    obtain ⟨a,good,read⟩ := (reached s).mp seen
    refine ⟨a,good,?_⟩
    change codec.encode done (machine.state done a) = r
    rw [read]
    exact packed
  · rintro ⟨a,good,packed⟩
    exact List.mem_map.mpr ⟨machine.state done a,(reached _).mpr ⟨a,good,rfl⟩,packed⟩

def readRecord {K V : Type} [DecidableEq K] (key : K) (fallback : V) : List (K × V) → V
  | [] => fallback
  | (name,value) :: rows => if name = key then value else readRecord key fallback rows

def writeActive {K V : Type} [DecidableEq K] (active : Finset K) (read : ↥active → V)
    (indices : List K) : List (K × V) :=
  indices.filterMap fun key => if live : key ∈ active then some (key,read ⟨key,live⟩) else none

theorem read_writeActive {K V : Type} [DecidableEq K] (active : Finset K) (read : ↥active → V)
    (fallback : V) {indices : List K} (i : ↥active) (covered : i.val ∈ indices) :
    readRecord i.val fallback (writeActive active read indices) = read i := by
  induction indices with
  | nil => exact (List.not_mem_nil covered).elim
  | cons key rest ih =>
    by_cases equal : key = i.val
    · subst key
      simp [writeActive,readRecord,i.property]
    · have tail : i.val ∈ rest := (List.mem_cons.mp covered).resolve_left (Ne.symm equal)
      by_cases live : key ∈ active
      · simpa [writeActive,readRecord,live,equal] using ih tail
      · simpa [writeActive,live] using ih tail

theorem writeActive_length {K V : Type} [DecidableEq K] (active : Finset K) (read : ↥active → V)
    (indices : List K) (distinct : indices.Nodup) (cover : ∀ i : ↥active, i.val ∈ indices) :
    (writeActive active read indices).length = active.card := by
  have keys (xs : List K) : (writeActive active read xs).map Prod.fst =
      xs.filter (fun key => decide (key ∈ active)) := by
    induction xs with
    | nil => rfl
    | cons x tail ih =>
      by_cases on : x ∈ active <;> simp [writeActive,on,← ih]
  have same : (indices.filter (fun key => decide (key ∈ active))).toFinset = active := by
    ext key
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun on => ⟨cover ⟨key,on⟩,on⟩⟩
  have length := congrArg List.length (keys indices)
  rw [List.length_map] at length
  rw [length,← List.toFinset_card_of_nodup (distinct.filter _),same]

abbrev PairRecord (I : Type) := List (Nat × Bool) × List (I × PairBits)

def pairCodec {I : Type} [Fintype I] [DecidableEq I]
    (indices : List I) (all : ∀ i, i ∈ indices) (names : List Nat) (net : PairNetwork I)
    (cover : CoversNames names net) : StateCodec (pairMachine indices all names net cover) where
  Record := PairRecord I
  eqRecord := inferInstance
  encode := fun done state =>
    (writeActive (liveNames done net) state.1 names,writeActive (activeFactors done net) state.2 indices)
  decode := fun _ r =>
    (fun v => readRecord v.val false r.1,fun i => readRecord i.val (false,false) r.2)
  decode_encode := by
    intro done s
    apply Prod.ext
    · funext v
      obtain ⟨_,i,p,used,position⟩ := mem_liveNames.mp v.property
      have found := cover i p (mem_todoPairs.mp used).1
      have covered : v.val ∈ names := by
        rcases position with first | second
        · rw [first]
          exact found.1
        · rw [second]
          exact found.2
      exact read_writeActive (liveNames done net) s.1 false v covered
    · funext i
      exact read_writeActive (activeFactors done net) s.2 (false,false) i (all i.val)

def clauseCodec {J : Type} [Fintype J] [DecidableEq J] (indices : List J) (cover : ∀ i, i ∈ indices)
    (rows : ClauseNetwork J) : StateCodec (clauseMachine indices cover rows) where
  Record := List (J × Bool)
  eqRecord := inferInstance
  encode := fun done state => writeActive (clauseActive done rows) state indices
  decode := fun _ r i => readRecord i.val false r
  decode_encode := by
    intro done s
    funext i
    exact read_writeActive (clauseActive done rows) s false i (cover i.val)

def productCodec {left right : StageMachine} (l : StateCodec left) (r : StateCodec right) :
    StateCodec (productMachine left right) where
  Record := l.Record × r.Record
  eqRecord :=
    letI := l.eqRecord
    letI := r.eqRecord
    inferInstance
  encode := fun done s => (l.encode done s.1,r.encode done s.2)
  decode := fun done s => (l.decode done s.1,r.decode done s.2)
  decode_encode := fun done s => Prod.ext (l.decode_encode done s.1) (r.decode_encode done s.2)

def solveRecorded {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (indices : List I) (allPairs : ∀ i, i ∈ indices) (order : List Nat) (net : PairNetwork I)
    (pairNames : CoversNames order net) (rows : ClauseNetwork J) (clauses : List J)
    (allClauses : ∀ i, i ∈ clauses) : Bool :=
  let codec := productCodec (pairCodec indices allPairs order net pairNames) (clauseCodec clauses allClauses rows)
  let seed := (mixedSeed net rows clauses).map (codec.encode ∅)
  !(runTable (recordMachine codec) ∅ seed order).isEmpty

theorem solveRecorded_eq_solveMixed {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (indices : List I) (allPairs : ∀ i, i ∈ indices) (order : List Nat) (net : PairNetwork I)
    (pairNames : CoversNames order net) (rows : ClauseNetwork J) (clauses : List J)
    (allClauses : ∀ i, i ∈ clauses) (unique : order.Nodup) :
    solveRecorded indices allPairs order net pairNames rows clauses allClauses =
      solveMixed indices allPairs order net pairNames rows clauses allClauses := by
  let codec := productCodec (pairCodec indices allPairs order net pairNames) (clauseCodec clauses allClauses rows)
  have valid := productMachine_correct (pairMachine_correct indices allPairs order net pairNames)
    (clauseMachine_correct clauses allClauses rows)
  have seed := mixedSeed_exact indices allPairs order net pairNames rows clauses allClauses
  have fresh : ∀ x ∈ order, x ∉ (∅ : Finset Nat) := by simp
  have recorded := runTable_nonempty (recordMachine_correct codec valid)
    (recordTable_exact codec seed) unique fresh
  have abstract := runTable_nonempty valid seed unique fresh
  exact Bool.eq_iff_iff.mpr (recorded.trans abstract.symm)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.solveRecorded_eq_solveMixed
