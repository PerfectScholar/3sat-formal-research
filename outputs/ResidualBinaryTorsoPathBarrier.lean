import ResidualBinaryTorsoPairSearchActual

/-! For a chain of opposite-sign ternary pairs, fixing two variables
in one edge cannot propagate beyond that edge. A remote edge stays wide. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.PathBarrier

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open PropagationRepair (opposite)
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)

set_option maxHeartbeats 1450000

def row (i : Nat) (b : Bool) : Clause Nat := [(2*i,b),(2*i+1,b),(2*i+2,b)]

def onEdge (i v : Nat) : Prop := 2*i ≤ v ∧ v ≤ 2*i+2

private theorem in_range {i : Nat} {b : Bool} {l : Literal Nat} (used : l ∈ row i b) : onEdge i l.1 := by
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> (unfold onEdge; dsimp; omega)

private theorem in_true {i : Nat} {b : Bool} {l : Literal Nat} (used : l ∈ row i b) :
    (l.1,true) ∈ row i true := by
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used ⊢
  rcases used with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem row_mem {n i : Nat} (inside : i < n) (b : Bool) : row i b ∈ path n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr inside,by cases b <;> simp [row]⟩

theorem path_row {n : Nat} {r : Clause Nat} (used : r ∈ path n) :
    ∃ i < n,∃ b : Bool,r = row i b := by
  obtain ⟨i,hi,inRows⟩ := List.mem_flatMap.mp used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inRows
  exact ⟨i,List.mem_range.mp hi,inRows.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)⟩

theorem path_width (n : Nat) (r : Clause Nat) (used : r ∈ path n) : r.length = 3 := by
  obtain ⟨i,_,b,rfl⟩ := path_row used
  rfl

theorem path_sat (n : Nat) : (path n).Satisfiable := by
  let a (v : Nat) := decide (v % 2 = 1)
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨i,_,b,rfl⟩ := path_row used
  cases b
  · refine (Clause.eval_eq_true_iff ..).mpr ⟨(2*i,false),List.mem_cons_self,?_⟩
    change decide ((2*i)%2 = 1) = false
    exact decide_eq_false (by omega)
  · refine (Clause.eval_eq_true_iff ..).mpr ⟨(2*i+1,true),List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
    change decide ((2*i+1)%2 = 1) = true
    exact decide_eq_true (by omega)

def CoversPath (n : Nat) (names : List Nat) : Prop :=
  ∀ i < n,∃ l ∈ row i true,l.1 ∈ names

theorem path_cover_lower {n : Nat} {names : List Nat} (covered : CoversPath n names) :
    (n+1)/2 ≤ names.length := by
  classical
  let count := (n+1)/2
  have existsAt (j : Nat) (h : j < count) : ∃ v, v ∈ names ∧ onEdge (2*j) v := by
    obtain ⟨l,used,inNames⟩ := covered (2*j) (by dsimp [count] at h; omega)
    exact ⟨l.1,inNames,in_range used⟩
  let pick (j : Nat) := if h : j < count then Classical.choose (existsAt j h) else 0
  have chosen (j : Nat) (h : j < count) : pick j ∈ names ∧ onEdge (2*j) (pick j) := by
    simpa only [pick,dite_eq_left h] using Classical.choose_spec (existsAt j h)
  have distinct : ((List.range count).map pick).Nodup := by
    apply (List.nodup_range (n := count)).map_on
    intro j hj t ht same
    have first := (chosen j (List.mem_range.mp hj)).2
    have second := (chosen t (List.mem_range.mp ht)).2
    unfold onEdge at first second
    omega
  have within : (List.range count).map pick ⊆ names := by
    intro v used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    exact (chosen j (List.mem_range.mp hj)).1
  simpa only [List.length_map,List.length_range,count] using distinct.length_le_of_subset within

theorem path_cover_attained (n : Nat) : ∃ names : List Nat,names.length = (n+1)/2 ∧ CoversPath n names := by
  let names := (List.range ((n+1)/2)).map (fun j => 4*j+2)
  refine ⟨names,by simp [names],?_⟩
  intro i hi
  let j := i/2
  have range : j < (n+1)/2 := by dsimp [j]; omega
  have picked : 4*j+2 ∈ names := List.mem_map_of_mem (List.mem_range.mpr range)
  have parity : i = 2*j ∨ i = 2*j+1 := by dsimp [j]; omega
  rcases parity with even | odd
  · have same : 4*j+2 = 2*i+2 := by omega
    exact ⟨(2*i+2,true),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),same ▸ picked⟩
  · have same : 4*j+2 = 2*i := by omega
    exact ⟨(2*i,true),List.mem_cons_self,same ▸ picked⟩

theorem path_no_cover {n : Nat} (enough : 5 ≤ n) : ¬ ∃ p,Covers (path n) p := by
  rintro ⟨p,cover⟩
  have both : CoversPath n [p.1,p.2] := by
    intro i hi
    obtain ⟨l,used,left | right⟩ := cover (row i true) (row_mem hi true) rfl
    · exact ⟨l,used,left.symm ▸ List.mem_cons_self⟩
    · exact ⟨l,used,right.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩
  have small := path_cover_lower both
  change (n+1)/2 ≤ 2 at small
  omega

private def Scoped (i : Nat) (k : Clause Nat) : Prop := ∀ l ∈ k,onEdge i l.1

private def Locality (i : Nat) (f : CNF Nat) : Prop :=
  ∀ r ∈ f,Scoped i r ∨
    ∃ l ∈ r,∃ m ∈ r,l.1 ≠ m.1 ∧ ¬ onEdge i l.1 ∧ ¬ onEdge i m.1

private theorem scoped_step {i : Nat} {p : Frame} (locality : Locality i p.1) {known : Clause Nat}
    (prior : Scoped i known) : Scoped i (step (p,known)) := by
  intro l used
  have reason : (known.contains l || p.1.any (enables known l)) = true := (List.mem_filter.mp used).2
  rcases Bool.or_eq_true_iff.mp reason with early | fresh
  · exact prior l (List.contains_iff_mem.mp early)
  · obtain ⟨r,hr,enabled⟩ := List.any_eq_true.mp fresh
    have each := Bool.and_eq_true_iff.mp enabled
    rcases locality r hr with inside | ⟨x,hx,y,hy,apart,outX,outY⟩
    · exact inside l (List.contains_iff_mem.mp each.1)
    · have ruledOut (m : Literal Nat) (seen : m ∈ r) (off : ¬ onEdge i m.1) (unequal : m.1 ≠ l.1) : False := by
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp each.2 m seen) with h | h
        · exact unequal (congrArg Prod.fst (beq_iff_eq.mp h))
        · exact off (prior (opposite m) (List.contains_iff_mem.mp h))
      by_cases same : x.1 = l.1
      · exact (ruledOut y hy outY (fun eq => apart (same.trans eq.symm))).elim
      · exact (ruledOut x hx outX same).elim

private theorem scoped_collect {i : Nat} {p : Frame} (locality : Locality i p.1) : Scoped i (collect p) := by
  have go (n : Nat) : Scoped i ((fun k => step (p,k))^[n] []) := by
    induction n with
    | zero => exact fun _ h => (List.not_mem_nil h).elim
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact scoped_step locality ih
  exact go p.2.length

private theorem outside_two {i j : Nat} (apart : i ≠ j) (b : Bool) :
    ∃ l ∈ row j b,∃ m ∈ row j b,l.1 ≠ m.1 ∧ ¬ onEdge i l.1 ∧ ¬ onEdge i m.1 := by
  by_cases before : j < i
  · refine ⟨(2*j,b),List.mem_cons_self,(2*j+1,b),List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
    simp only [onEdge]
    omega
  · refine ⟨(2*j+1,b),List.mem_cons_of_mem _ List.mem_cons_self,(2*j+2,b),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩
    simp only [onEdge]
    omega

private theorem restrict_keep {r : Clause Nat} {v : Nat} {b : Bool} {l : Literal Nat}
    (used : l ∈ r) (off : l.1 ≠ v) : l ∈ r.filter (fun q => decide (q ≠ (v,!b))) :=
  List.mem_filter.mpr ⟨used,decide_eq_true (fun same => off (congrArg Prod.fst same))⟩

theorem cofactor_local {n i : Nat} {s : SeedPair} (left : onEdge i s.1.1) (right : onEdge i s.2.1) :
    Locality i (cofactor (path n,s)) := by
  intro r used
  obtain ⟨mid,hm,_,second⟩ := CNF.mem_restrict.mp used
  obtain ⟨source,hs,_,first⟩ := CNF.mem_restrict.mp hm
  obtain ⟨j,_,b,rfl⟩ := path_row hs
  by_cases same : i = j
  · subst j
    left
    intro l used
    rw [← second] at used
    have inMid := (List.mem_filter.mp used).1
    rw [← first] at inMid
    exact in_range (List.mem_filter.mp inMid).1
  · obtain ⟨l,hl,m,hm,apart,offL,offM⟩ := outside_two same b
    have retained (p : Literal Nat) (on : p ∈ row j b) (off : ¬ onEdge i p.1) : p ∈ r := by
      have firstPass := restrict_keep (v := s.1.1) (b := !s.1.2) on (fun eq => off (eq ▸ left))
      have secondPass := restrict_keep (v := s.2.1) (b := !s.2.2) (first ▸ firstPass) (fun eq => off (eq ▸ right))
      exact second ▸ secondPass
    exact .inr ⟨l,retained l hl offL,m,retained m hm offM,apart,offL,offM⟩

theorem facts_local {n i : Nat} {s : SeedPair} (left : onEdge i s.1.1) (right : onEdge i s.2.1) :
    Scoped i (CompletePhase.facts (path n) s) :=
  scoped_collect (cofactor_local left right)

private theorem keep_row {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (v : Nat) (b : Bool)
    (away : ∀ l ∈ r,l.1 ≠ v) : r ∈ f.restrict v b := by
  refine CNF.mem_restrict.mpr ⟨r,used,fun h => away (v,b) h rfl,?_⟩
  exact List.filter_eq_self.mpr (fun l used => decide_eq_true (fun eq => away l used (congrArg Prod.fst eq)))

private theorem empty_binaries (n : Nat) : binaryPart (path n) = [] := by
  exact List.filter_eq_nil_iff.mpr (fun r used => by simp [path_width n r used])

private theorem all_wide (n : Nat) : widePart (path n) = path n := by
  exact List.filter_eq_self.mpr (fun r used => by simp [path_width n r used])

private theorem empty_torso_no_force {i : Nat} {k : Clause Nat} (known : Scoped i k)
    {l : Literal Nat} (off : ¬ onEdge i l.1) :
    UnitConsequences.query (GuardImplicationTable.build [],k,l) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨r,used,good⟩ := List.any_eq_true.mp hit
  rcases List.mem_cons.mp used with rfl | pair
  · let a : Nat → Bool := fun _ => !l.2
    have yes := (clauseCheck_exact (by simp) [l] (by simp)).mp good a rfl
    obtain ⟨m,here,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain rfl := List.mem_singleton.mp here
    cases b : m.2 <;> simp [a,b] at bit
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp pair
    have apart : p.1 ≠ l.1 := fun eq => off (eq ▸ known p hp)
    let a (v : Nat) : Bool := if v = l.1 then !l.2 else p.2
    have yes := (clauseCheck_exact (by simp) [opposite p,l] (by simp)).mp good a rfl
    obtain ⟨m,here,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl
    · change a p.1 = !p.2 at bit
      cases b : p.2 <;> simp [a,apart,b] at bit
    · cases b : m.2 <;> simp [a,b] at bit

private theorem remote_row {n i : Nat} (enough : 4 ≤ n) (used : i < n) :
    ∃ j < n,∀ (b : Bool) (l : Literal Nat),l ∈ row j b → ¬ onEdge i l.1 := by
  by_cases small : i ≤ 1
  · refine ⟨i+2,by omega,fun b l inRow close => ?_⟩
    have apart := in_range inRow
    unfold onEdge at apart close
    omega
  · refine ⟨0,by omega,fun b l inRow close => ?_⟩
    have apart := in_range inRow
    unfold onEdge at apart close
    omega

theorem wide_row_survives {n i : Nat} (enough : 4 ≤ n) (used : i < n) {s : SeedPair}
    (left : onEdge i s.1.1) (right : onEdge i s.2.1) :
    ∃ r ∈ CompletePhase.compiled (path n) s,r.length = 3 := by
  let k := CompletePhase.facts (path n) s
  obtain ⟨j,hj,far⟩ := remote_row enough used
  let r := row j true
  let oracle := GuardImplicationTable.build ([] : CNF Nat)
  let retained := MinimumUnits.basis (oracle,pins s ++ k)
  let rest := CompletePhase.stripAll (cofactor (path n,s),k)
  have learned : Scoped i k := facts_local left right
  have pinned : Scoped i (pins s) := by
    intro l hl
    simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact left
    · exact right
  have localFacts : Scoped i retained := by
    intro l hl
    rcases List.mem_append.mp (MinimumUnits.basis_subset _ _ hl) with h | h
    · exact pinned l h
    · exact learned l h
  have present : r ∈ cofactor (path n,s) :=
    keep_row (keep_row (row_mem hj true) s.1.1 (!s.1.2) (fun l hl eq => far true l hl (eq ▸ left)))
      s.2.1 (!s.2.2) (fun l hl eq => far true l hl (eq ▸ right))
  have same : BinaryConflict.strip (k,r) = r := by
    apply List.filter_eq_self.mpr
    intro l hl
    have no : opposite l ∉ k := fun present => far true l hl (learned (opposite l) present)
    simp [no]
  have kept : r ∈ rest := List.mem_map.mpr ⟨r,present,same⟩
  have notImplied : ImpliedRows.baseCovers (oracle,r) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have implies := (ImpliedRows.base_covers_exact (by simp) r).mp hit
    have yes := implies (fun _ => false) rfl (fun _ h => (List.not_mem_nil h).elim)
    simp [r,row,Clause.eval_cons,Clause.eval_nil,Literal.eval] at yes
  have notFixed : r.any (ImpliedRows.forcedLetters ((oracle,retained),rest)).contains = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨l,hl,claimed⟩ := List.any_eq_true.mp hit
    have learned := (List.mem_filter.mp (List.contains_iff_mem.mp claimed)).2
    rw [empty_torso_no_force localFacts (far true l hl)] at learned
    cases learned
  refine ⟨r,?_ ,rfl⟩
  unfold CompletePhase.compiled CompletePhase.compileWith
  rw [empty_binaries,all_wide]
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨kept,?_⟩
  change (!(ImpliedRows.baseCovers (oracle,r) ||
    r.any (ImpliedRows.forcedLetters ((oracle,retained),rest)).contains)) = true
  rw [notImplied,notFixed]
  rfl

private theorem scheduled_on_edge {n : Nat} {p : Ends} (used : p ∈ schedule (path n)) :
    ∃ i < n,onEdge i p.1 ∧ onEdge i p.2 := by
  obtain ⟨s,scheduled,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_filter.mp used).1)
  obtain ⟨r,hr,seed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp scheduled)
  obtain ⟨i,inRange,b,rfl⟩ := path_row hr
  have first : 2*i < 2*i+1 := by omega
  have second : 2*i < 2*i+2 := by omega
  have third : 2*i+1 < 2*i+2 := by omega
  simp only [row,rowSeeds,canonicalSeed,first,second,third,ite_true,List.mem_cons,List.not_mem_nil,or_false] at seed
  refine ⟨i,inRange,?_⟩
  rcases seed with rfl | rfl | rfl <;> (simp only [endpoints,onEdge]; omega)

private theorem phase_no_positive {f : CNF Nat} {s : SeedPair} (openCase : CompletePhase.solve (f,s) = none) :
    phase (prepare f,s) ≠ some true := by
  intro yes
  change (if UnitConsequences.rejects (GuardImplicationTable.build (binaryPart f),pins s) then some false else
    if conflict (cofactor (f,s),CompletePhase.facts f s) ||
      UnitConsequences.rejects (GuardImplicationTable.build (binaryPart f),pins s ++ CompletePhase.facts f s)
    then some false else CompletePhase.solve (f,s)) = some true at yes
  split at yes
  · cases yes
  · split at yes
    · cases yes
    · rw [openCase] at yes
      cases yes

theorem scheduled_pairs_open {n : Nat} (enough : 4 ≤ n) {p : Ends} (used : p ∈ schedule (path n)) :
    pairAnswer (prepare (path n),p) = none := by
  obtain ⟨i,hi,left,right⟩ := scheduled_on_edge used
  cases out : pairAnswer (prepare (path n),p) with
  | none => rfl
  | some b =>
    cases b
    · exact Bool.noConfusion ((pair_sound out).mpr (path_sat n))
    · obtain ⟨bit,_,yes⟩ := (pair_true_iff (path n) p).mp out
      have stays := wide_row_survives enough hi (s := assign (p,bit)) left right
      have notYes := phase_no_positive ((CompletePhase.solve_none_iff ..).mpr
        (stays.imp (fun r ⟨used,size⟩ => ⟨used,by omega⟩)))
      exact (notYes yes).elim

theorem covering_solver_open {n : Nat} (enough : 4 ≤ n) : CoveringPhases.solve (path n) = none := by
  have early : TwoTerminal.finishBinary (path n) = none := by
    unfold TwoTerminal.finishBinary
    change (if (path n).all (fun r => decide (r.length ≤ 2)) then _ else _) = _
    refine ite_eq_right ?_
    intro good
    have width : (row 0 true).length ≤ 2 :=
      of_decide_eq_true (List.all_eq_true.mp good _ (row_mem (by omega) true))
    contradiction
  exact (solve_none_iff early).mpr (fun _ used => scheduled_pairs_open enough used)

section Connectivity

open PhaseJoin.Cofactor
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (discover_mem catalogue_ready seed_hit seed_catalogued)

private theorem contains_edge {n i : Nat} {names : List Nat}
    (group : names ∈ ClosedComponentSqueeze.components (path n)) (active : i < n)
    {l : Literal Nat} (used : l ∈ row i true) (here : l.1 ∈ names) :
    ∀ m ∈ row i true,m.1 ∈ names := by
  have rowHere : row i true ∈ TwoTerminal.localRows (path n) names :=
    TwoTerminal.mem_local.mpr ⟨row_mem active true,l,used,here⟩
  exact fun _ listed => ClosedComponentSqueeze.components_closed group rowHere listed

private theorem all_components_meet_start {n : Nat} {names : List Nat}
    (part : names ∈ ClosedComponentSqueeze.components (path n)) :
    0 ∈ names := by
  classical
  let q := ClosedComponentSqueeze.allNames (path n)
  have fromCatalogue := discover_mem.mp part
  obtain ⟨v,live,atSeed⟩ := Blocks.block_cases fromCatalogue
  have inNames : v ∈ names := atSeed ▸ seed_hit live
  have used : v ∈ (path n).vars := CNF.mem_distinctVars.mp (Blocks.mem_active.mp live).1
  obtain ⟨r,source,b,hit⟩ := CNF.mem_vars.mp used
  obtain ⟨i,hi,bit,rfl⟩ := path_row source
  have meeting : ∃ j, j < n ∧ ∃ l ∈ row j true,l.1 ∈ names :=
    ⟨i,hi,(v,true),in_true hit,inNames⟩
  let j := Nat.find meeting
  have first : j < n ∧ ∃ l ∈ row j true,l.1 ∈ names := Nat.find_spec meeting
  obtain ⟨bound,l,mem,near⟩ := first
  have entire := contains_edge part bound mem near
  have zero : j = 0 := by
    by_contra positive
    have start : 2*j ∈ names := entire _ List.mem_cons_self
    have tag : 2*(j-1)+2 = 2*j := by omega
    have earlier : j-1 < n ∧ ∃ l ∈ row (j-1) true,l.1 ∈ names := by
      refine ⟨by omega,(2*(j-1)+2,true),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩
      exact tag.symm ▸ start
    have min : j ≤ j-1 := Nat.find_min' meeting earlier
    omega
  have start : 2*j ∈ names := entire _ List.mem_cons_self
  simpa only [zero,Nat.mul_zero] using start

theorem one_component (n : Nat) :
    (CoveringPhases.Components.pieces (path n)).length ≤ 1 := by
  let groups := ClosedComponentSqueeze.components (path n)
  let q := ClosedComponentSqueeze.allNames (path n)
  have unique := (ClosedComponentSqueeze.components_count (path n)).1
  have atMost : groups.length ≤ 1 := by
    cases seen : groups with
    | nil => decide
    | cons head rest =>
      have headIn : head ∈ groups := seen.symm ▸ List.mem_cons_self
      have subset : groups ⊆ [head] := by
        intro part hi
        have same := Blocks.overlap_equal (catalogue_ready q) (discover_mem.mp hi) (discover_mem.mp headIn)
          (all_components_meet_start hi) (all_components_meet_start headIn)
        exact List.mem_singleton.mpr same
      have length := unique.length_le_of_subset subset
      change groups.length ≤ 1 at length
      simpa only [seen,List.length_singleton] using length
  simpa only [CoveringPhases.Components.pieces,List.length_map] using atMost

theorem path_connected {n : Nat} (nonzero : 0 < n) :
    (CoveringPhases.Components.pieces (path n)).length = 1 := by
  let q := ClosedComponentSqueeze.allNames (path n)
  have used : 0 ∈ (path n).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨row 0 true,row_mem nonzero true,true,List.mem_cons_self⟩)
  have active : 0 ∈ Blocks.active q := Blocks.mem_active.mpr ⟨used,used⟩
  have has := List.mem_map_of_mem (discover_mem.mpr (seed_catalogued active))
    (f := fun names => (names,TwoTerminal.localRows (path n) names))
  have positive : 0 < (CoveringPhases.Components.pieces (path n)).length := List.length_pos_of_mem has
  have upper := one_component n
  omega

private theorem no_empty_row (n : Nat) : (path n).contains [] = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  have bad := path_width n [] (List.contains_iff_mem.mp found)
  contradiction

theorem component_solver_open {n : Nat} (enough : 4 ≤ n) :
    CoveringPhases.Components.solve (path n) = none := by
  rw [CoveringPhases.Components.solve,no_empty_row]
  simp only [Bool.false_eq_true,ite_false,CoveringPhases.Components.finish,ite_eq_left (one_component n)]
  exact covering_solver_open enough

theorem pair_search_open {n : Nat} (enough : 5 ≤ n) : attempt (path n) = none := by
  have width : WidthThree (path n) := fun r used => (path_width n r used).le
  have tri : ∃ r ∈ path n,r.length = 3 := ⟨row 0 true,row_mem (by omega) true,rfl⟩
  exact (attempt_none_iff width tri).mpr (path_no_cover enough)

theorem enlarged_solver_open {n : Nat} (enough : 5 ≤ n) : ComponentSearch.solve (path n) = none := by
  have earlier := covering_solver_open (n := n) (by omega)
  rw [ComponentSearch.solve,no_empty_row]
  simp only [Bool.false_eq_true,ite_false,pair_search_open enough,Option.orElse_none,ComponentSearch.finish,
    ite_eq_left (one_component n)]
  exact earlier

theorem four_edge_gain :
    CoveringPhases.Components.solve (path 4) = none ∧ ComponentSearch.solve (path 4) = some true := by
  have width : WidthThree (path 4) := fun r used => (path_width _ r used).le
  have cover : Covers (path 4) (2,6) := by
    intro r used _
    obtain ⟨i,hi,b,rfl⟩ := path_row used
    interval_cases i
    · exact ⟨(2,b),by simp [row],.inl rfl⟩
    · exact ⟨(2,b),by simp [row],.inl rfl⟩
    · exact ⟨(6,b),by simp [row],.inr rfl⟩
    · exact ⟨(6,b),by simp [row],.inr rfl⟩
  obtain ⟨b,hit⟩ := ComponentSearch.solve_of_whole_cover width ⟨_,cover⟩
  have positive := (ComponentSearch.solve_sound hit).mpr (path_sat 4)
  exact ⟨component_solver_open (by decide),positive ▸ hit⟩

end Connectivity

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.PathBarrier
