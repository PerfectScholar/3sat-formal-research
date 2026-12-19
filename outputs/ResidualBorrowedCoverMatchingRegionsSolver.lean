import ResidualBorrowedCoverMatchingRegions

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.ChainMatching (clash)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1500000

abbrev Mark := Job × Nat
abbrev Marks := List Mark
abbrev Mode := List (Mark × Bool)
abbrev Reply := Clause' × Option (List Job)
abbrev Board := Names × (Marks × List Reply)

def disagrees (table : Rows) (a b : Job) : Bool :=
  (leftKey a != leftKey b) && (rightKey a != rightKey b) && clash table a.1 b.1

def observed (table : Rows) (js : List Job) : Marks :=
  (js.filter (fun a => js.any (fun b => disagrees table a b || disagrees table b a))).dedup.zipIdx

def localMarks (ns : Names) (ms : Marks) : Marks :=
  ms.filter (fun m => onPart ns m.1)

def pairDenial (a b : Mark) : Clause' := [(a.2,false),(b.2,false)]

def globalClauses (table : Rows) (ms : Marks) : Rows :=
  ms.flatMap fun a => (ms.filter fun b => disagrees table a.1 b.1).map (pairDenial a)

def restrictJob (pin : Mark × Bool) (j : Job) : Bool :=
  if pin.2 then (leftKey pin.1.1 != leftKey j) || (pin.1.1 == j) else pin.1.1 != j

def restrictJobs (js : List Job) (mode : Mode) : List Job :=
  js.filter fun j => mode.all (fun s => restrictJob s j)

def denies (mode : Mode) : Clause' := mode.map fun (m,b) => (m.2,!b)

def phaseMask (ms : Marks) (bits : Bool × Bool) : Mode :=
  ms.zipIdx.map fun (m,i) => (m,if i == 0 then bits.1 else bits.2)

def phases : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def reply (n : Nat) (js : List Job) (ms : Marks) (bits : Bool × Bool) : Reply :=
  let mode := phaseMask ms bits
  let found := maximum (restrictJobs js mode)
  (denies mode,if found.length == n then some found else none)

def oneBoard (rows : Names) (js : List Job) (ms : Marks) (ns : Names) : Board :=
  let localMs := localMarks ns ms
  (ns,localMs,phases.map (reply (localLeft rows ns).length (localJobs ns js) localMs))

def boards (rows : Names) (js : List Job) (ms : Marks) : List Board :=
  (parts rows js).map (oneBoard rows js ms)

def rejectRows (b : Board) : Rows := (b.2.2.filter (fun t => t.2.isNone)).map Prod.fst

def compiled (table : Rows) (ms : Marks) (plan : List Board) : Rows :=
  globalClauses table ms ++ plan.flatMap rejectRows

def readBoard (a : Nat → Bool) (b : Board) : List Job :=
  (b.2.2.findSome? fun t => if t.1.eval a then none else t.2).getD []

def recovered (g : Rows) (plan : List Board) : List Nat :=
  (plan.flatMap (readBoard (TwoSAT.assignment g))).map Prod.fst

def fitsWidth (plan : List Board) : Bool := plan.all fun b => decide (b.2.1.length ≤ 2)

def solveBoard (table : Rows) (ms : Marks) (plan : List Board) : Verdict :=
  if fitsWidth plan then
    let g := compiled table ms plan
    if TwoSAT.solve g then some (some (recovered g plan)) else some none
  else none

def prepare (f : Rows) : Marks × List Board :=
  let js := catalogue f
  let ms := observed (collisions f) js
  (ms,boards (List.range (domains f).length) js ms)

def solveRegions (f : Rows) : Verdict :=
  if f.all legalRow then
    let p := prepare f
    solveBoard (collisions f) p.1 p.2
  else none

def Status (ps : List Job) (a : Nat → Bool) (m : Mark) : Prop :=
  a m.2 = true ↔ m.1 ∈ ps

def Realizes (ps : List Job) (mode : Mode) : Prop :=
  ∀ s ∈ mode,s.2 = true ↔ s.1.1 ∈ ps

theorem mark_source {table : Rows} {js : List Job} {m : Mark}
    (hm : m ∈ observed table js) : m.1 ∈ js := by
  have seen := List.mem_map_of_mem (f := Prod.fst) hm
  rw [observed,List.zipIdx_map_fst] at seen
  exact (List.mem_filter.mp (List.mem_dedup.mp seen)).1

theorem marks_idx_unique (table : Rows) (js : List Job) : ((observed table js).map Prod.snd).Nodup := by
  simp [observed,List.zipIdx_map_snd,List.nodup_range']

private theorem pair_has_marks {table : Rows} {js : List Job} {a b : Job} (ha : a ∈ js) (hb : b ∈ js)
    (bad : disagrees table a b = true) :
    (∃ i, (a,i) ∈ observed table js) ∧ (∃ j,(b,j) ∈ observed table js) := by
  have present {u : Job} (used : u ∈ js) (test : (js.any fun v => disagrees table u v || disagrees table v u) = true) :
      ∃ i, (u,i) ∈ observed table js := by
    have h : u ∈ (observed table js).map Prod.fst := by
      rw [observed,List.zipIdx_map_fst]
      exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨used,test⟩)
    obtain ⟨⟨_,i⟩,src,eq⟩ := List.mem_map.mp h
    subst u
    exact ⟨i,src⟩
  exact ⟨present ha (List.any_eq_true.mpr ⟨b,hb,Bool.or_eq_true_iff.mpr (.inl bad)⟩),
    present hb (List.any_eq_true.mpr ⟨a,ha,Bool.or_eq_true_iff.mpr (.inr bad)⟩)⟩

theorem local_mark_iff {ns : Names} {ms : Marks} {m : Mark} :
    m ∈ localMarks ns ms ↔ m ∈ ms ∧ rowNo m.1 ∈ ns := by
  simp [localMarks,onPart,List.mem_filter]

private theorem phase_places (ms : Marks) (bits : Bool × Bool) : ((phaseMask ms bits).map Prod.fst) = ms := by
  simp [phaseMask,List.map_map,Function.comp_def,List.zipIdx_map_fst]

private theorem phase_width (ms : Marks) (b : Bool × Bool) : (denies (phaseMask ms b)).length = ms.length := by
  simp [denies,phaseMask]

private theorem modes_cover (ms : Marks) (width : ms.length ≤ 2) (a : Nat → Bool) :
    ∃ bits ∈ phases, ∀ s ∈ phaseMask ms bits,a s.1.2 = s.2 := by
  cases ms with
  | nil => exact ⟨(false,false),by simp [phases],by simp [phaseMask]⟩
  | cons x xs =>
    cases xs with
    | nil =>
      refine ⟨(a x.2,false),?_,?_⟩
      · cases a x.2 <;> simp [phases]
      · simp [phaseMask]
    | cons y ys =>
      cases ys with
      | nil =>
        refine ⟨(a x.2,a y.2),?_,?_⟩
        · cases a x.2 <;> cases a y.2 <;> simp [phases]
        · simp [phaseMask]
      | cons z zs => simp at width

theorem denial_read (mode : Mode) (a : Nat → Bool) :
    (denies mode).eval a = false ↔ ∀ s ∈ mode,a s.1.2 = s.2 := by
  rw [Clause.eval_eq_false_iff]
  constructor
  · intro off s hs
    have no := off (s.1.2,!s.2) (List.mem_map_of_mem hs)
    cases bit : s.2 <;> simp [bit] at no ⊢ <;> exact no
  · intro same l hl
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    have good := same s hs
    cases bit : s.2 <;> simp [bit,good]

theorem restricted_full_from {left : List Clause'} {js ps : List Job} (mode : Mode)
    (input : Full left js ps) (fits : Realizes ps mode) : Full left (restrictJobs js mode) ps := by
  refine ⟨?_,input.leftUnique,input.rightUnique,input.count⟩
  intro j hj
  refine List.mem_filter.mpr ⟨input.available hj,List.all_eq_true.mpr fun s hs => ?_⟩
  cases bit : s.2
  · have no : s.1.1 ≠ j := fun eq => Bool.false_ne_true (bit.symm.trans ((fits s hs).mpr (eq.symm ▸ hj)))
    simp [restrictJob,bit,no]
  · have used := (fits s hs).mp bit
    by_cases same : leftKey s.1.1 = leftKey j
    · have equal := List.inj_on_of_nodup_map input.leftUnique used hj same
      simp [restrictJob,bit,equal]
    · simp [restrictJob,bit,same]

theorem restricted_full_to {left : List Clause'} {js ps : List Job} (unique : left.Nodup)
    (scope : InScope left js) (mode : Mode) (contained : ∀ s ∈ mode,s.1.1 ∈ js)
    (input : Full left (restrictJobs js mode) ps) : Full left js ps ∧ Realizes ps mode := by
  refine ⟨⟨fun _ h => (List.mem_filter.mp (input.available h)).1,input.leftUnique,input.rightUnique,input.count⟩,?_⟩
  intro s hs
  have localScope : InScope left (restrictJobs js mode) := fun j hj => scope j (List.mem_filter.mp hj).1
  cases bit : s.2
  · refine ⟨fun impossible => False.elim (Bool.false_ne_true impossible),?_⟩
    intro used
    have conflict := List.all_eq_true.mp (List.mem_filter.mp (input.available used)).2 s hs
    simp [restrictJob,bit] at conflict
  · refine ⟨fun _ => ?_,fun _ => rfl⟩
    obtain ⟨j,hj,key⟩ := full_uses_row unique localScope input (scope _ (contained s hs))
    have keep := List.all_eq_true.mp (List.mem_filter.mp (input.available hj)).2 s hs
    have same : s.1.1 = j := by simpa [restrictJob,bit,key] using keep
    exact same.symm ▸ hj

private theorem reply_correct {left : List Clause'} {js : List Job} {ms : Marks} {bits : Bool × Bool}
    (scope : InScope left js) :
    (reply left.length js ms bits).2.isSome = true ↔
      ∃ ps, Full left (restrictJobs js (phaseMask ms bits)) ps := by
  have restricted : InScope left (restrictJobs js (phaseMask ms bits)) :=
    fun j hj => scope j (List.mem_filter.mp hj).1
  simpa [reply,reaches] using (reaches_exact restricted)

private theorem reply_full {left : List Clause'} {js : List Job} {ms : Marks} {bits : Bool × Bool} {ps : List Job}
    (found : (reply left.length js ms bits).2 = some ps) :
    Full left (restrictJobs js (phaseMask ms bits)) ps := by
  simp only [reply] at found
  split at found
  next yes =>
    have same := Option.some.inj found
    subst ps
    exact ⟨maximum_available,maximum_left _,maximum_right _,beq_iff_eq.mp yes⟩
  next => contradiction

private theorem board_chosen_full {rows ns : Names} {js : List Job} {ms : Marks} {a : Nat → Bool}
    (unique : rows.Nodup) (scope : InScope (rows.map rowKey) js)
    (inside : ∀ m ∈ ms,m.1 ∈ js) (width : (localMarks ns ms).length ≤ 2)
    (checks : (rejectRows (oneBoard rows js ms ns)).eval a = true) :
    let ps := readBoard a (oneBoard rows js ms ns)
    Full (localLeft rows ns) (localJobs ns js) ps ∧ ∀ m ∈ localMarks ns ms, Status ps a m := by
  let lm := localMarks ns ms
  let rowCount := (localLeft rows ns).length
  let js' := localJobs ns js
  obtain ⟨bits,offered,agrees⟩ := modes_cover lm width a
  have denyFalse := (denial_read _ _).mpr agrees
  have seen : reply rowCount js' lm bits ∈ (oneBoard rows js ms ns).2.2 := List.mem_map_of_mem offered
  have nonempty : (reply rowCount js' lm bits).2.isSome = true := by
    cases result : (reply rowCount js' lm bits).2 with
    | some _ => rfl
    | none =>
      have included : (reply rowCount js' lm bits).1 ∈ rejectRows (oneBoard rows js ms ns) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,by simp [result]⟩)
      have possible := (CNF.eval_eq_true_iff ..).mp checks _ included
      change (denies (phaseMask lm bits)).eval a = true at possible
      rw [denyFalse] at possible
      contradiction
  let rs := (oneBoard rows js ms ns).2.2
  let choice (r : Reply) := if r.1.eval a then none else r.2
  have has : ∃ out,rs.findSome? choice = some out := by
    cases hit : rs.findSome? choice with
    | some _ => exact ⟨_,rfl⟩
    | none =>
      have failed := List.findSome?_eq_none_iff.mp hit _ seen
      change (if (denies (phaseMask lm bits)).eval a then none else (reply rowCount js' lm bits).2) = none at failed
      rw [denyFalse] at failed
      simp only [Bool.false_eq_true,ite_false] at failed
      simp [failed] at nonempty
  obtain ⟨picked,result⟩ := has
  have out : readBoard a (oneBoard rows js ms ns) = picked := by
    change (rs.findSome? choice).getD [] = picked
    rw [result]
    rfl
  rw [out]
  obtain ⟨_,r,_,eq,read,_⟩ := List.findSome?_eq_some_iff.mp result
  have used : r ∈ rs := by rw [eq]; simp
  obtain ⟨modeBits,_,rfl⟩ := List.mem_map.mp used
  have rejected : (denies (phaseMask lm modeBits)).eval a = false := by
    cases h : (denies (phaseMask lm modeBits)).eval a
    · rfl
    · change (if (denies (phaseMask lm modeBits)).eval a then none else _) = some picked at read
      simp [h] at read
  have got : (reply rowCount js' lm modeBits).2 = some picked := by
    change (if (denies (phaseMask lm modeBits)).eval a then none else _) = _ at read
    simpa [rejected] using read
  have raw := reply_full got
  have contained : ∀ s ∈ phaseMask lm modeBits,s.1.1 ∈ js' := by
    intro s hs
    have marked : s.1 ∈ lm := by rw [← phase_places lm modeBits]; exact List.mem_map_of_mem hs
    obtain ⟨old,near⟩ := local_mark_iff.mp marked
    exact local_jobs_iff.mpr ⟨inside _ old,near⟩
  obtain ⟨full,realizes⟩ := restricted_full_to (local_left_unique unique ns) (local_scope scope) _ contained raw
  refine ⟨full,fun m hm => ?_⟩
  have projected : m ∈ (phaseMask lm modeBits).map Prod.fst := by rw [phase_places]; exact hm
  obtain ⟨s,hs,same⟩ := List.mem_map.mp projected
  subst m
  change (a s.1.2 = true ↔ s.1.1 ∈ picked)
  rw [(denial_read ..).mp rejected s hs]
  exact realizes s hs

private theorem board_constraints_hold {rows ns : Names} {js ps : List Job} {ms : Marks} {a : Nat → Bool}
    (scope : InScope (rows.map rowKey) js) (full : Full (localLeft rows ns) (localJobs ns js) ps)
    (bitsOf : ∀ m ∈ localMarks ns ms,Status ps a m) :
    (rejectRows (oneBoard rows js ms ns)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨rep,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨rh,failed⟩ := List.mem_filter.mp used
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp rh
  apply Bool.eq_true_of_not_eq_false
  intro violates
  have agrees := (denial_read _ _).mp violates
  have realizes : Realizes ps (phaseMask (localMarks ns ms) bits) := by
    intro s hs
    have marked : s.1 ∈ localMarks ns ms := by
      rw [← phase_places (localMarks ns ms) bits]
      exact List.mem_map_of_mem hs
    rw [← agrees s hs]
    exact bitsOf _ marked
  have possible := (reply_correct (local_scope scope)).mpr ⟨ps,restricted_full_from _ full realizes⟩
  cases h : (reply (localLeft rows ns).length (localJobs ns js) (localMarks ns ms) bits).2 <;> simp_all

theorem clauses_width {table : Rows} {ms : Marks} {plan : List Board}
    (boardsAre : ∀ b ∈ plan,∃ rows js ns, b = oneBoard rows js ms ns)
    (width : fitsWidth plan = true) :
    ∀ r ∈ compiled table ms plan,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with global | near
  · obtain ⟨_,_,picked⟩ := List.mem_flatMap.mp global
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp picked
    exact le_rfl
  · obtain ⟨b,hb,picked⟩ := List.mem_flatMap.mp near
    have thin := of_decide_eq_true (List.all_eq_true.mp width b hb)
    obtain ⟨rows,js,ns,rfl⟩ := boardsAre b hb
    obtain ⟨rep,hrep,rfl⟩ := List.mem_map.mp picked
    obtain ⟨bits,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hrep).1
    simpa only [reply,phase_width,oneBoard] using thin

theorem globals_sound {table : Rows} {js ps : List Job} {left : List Clause'} {a : Nat → Bool}
    (full : Full left js ps) (status : ∀ m ∈ observed table js,Status ps a m)
    (model : (globalClauses table (observed table js)).eval a = true) : Safe table ps := by
  intro j hj k hk apart
  apply Bool.eq_false_of_not_eq_true
  intro bad
  have resources : rightKey j ≠ rightKey k := fun eq =>
    apart (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique hj hk eq))
  have link : disagrees table j k = true := by simp [disagrees,apart,resources,bad]
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := pair_has_marks (full.available hj) (full.available hk) link
  have inCNF : pairDenial (j,u) (k,v) ∈ globalClauses table (observed table js) :=
    List.mem_flatMap.mpr ⟨(j,u),hu,List.mem_map_of_mem (List.mem_filter.mpr ⟨hv,link⟩)⟩
  have impossible := (CNF.eval_eq_true_iff ..).mp model _ inCNF
  have first := (status _ hu).mpr hj
  have second := (status _ hv).mpr hk
  simp [pairDenial,Clause.eval_cons,Literal.eval,first,second] at impossible

theorem globals_hold {table : Rows} {js ps : List Job} {a : Nat → Bool}
    (safe : Safe table ps) (status : ∀ m ∈ observed table js,Status ps a m) :
    (globalClauses table (observed table js)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨j,hj,step⟩ := List.mem_flatMap.mp hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp step
  obtain ⟨kLive,check⟩ := List.mem_filter.mp hk
  have lk : leftKey j.1 ≠ leftKey k.1 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1
  have incompatible := (Bool.and_eq_true_iff.mp check).2
  apply Bool.eq_true_of_not_eq_false
  intro falsehood
  have first : a j.2 = true := (Clause.eval_eq_false_iff ..).mp falsehood (j.2,false) (by simp [pairDenial])
  have second : a k.2 = true := (Clause.eval_eq_false_iff ..).mp falsehood (k.2,false) (by simp [pairDenial])
  exact Bool.false_ne_true ((safe _ ((status _ hj).mp first) _ ((status _ kLive).mp second) lk).symm.trans incompatible)

theorem source_left_rows (f : Rows) : (List.range (domains f).length).map rowKey = leftRows f := by
  calc
    _ = ((domains f).map Prod.snd).map rowKey := by
      simp only [domains,List.length_zipIdx,List.zipIdx_map_snd,List.range_eq_range']
    _ = _ := by simp only [leftRows,List.map_map,Function.comp_def]

private theorem matches_compile {rows : Names} {js : List Job} {table : Rows} (unique : rows.Nodup)
    (scope : InScope (rows.map rowKey) js)
    (width : fitsWidth (boards rows js (observed table js)) = true) {a : Nat → Bool}
    (model : (compiled table (observed table js) (boards rows js (observed table js))).eval a = true) :
    let ps := (boards rows js (observed table js)).flatMap (readBoard a)
    Full (rows.map rowKey) js ps ∧ Safe table ps := by
  let ms := observed table js
  let pick (ns : Names) := readBoard a (oneBoard rows js ms ns)
  have near (ns : Names) (hn : ns ∈ parts rows js) :
      Full (localLeft rows ns) (localJobs ns js) (pick ns) ∧
        ∀ m ∈ localMarks ns ms,Status (pick ns) a m := by
    have inBoard : oneBoard rows js ms ns ∈ boards rows js ms := List.mem_map_of_mem hn
    have thin := of_decide_eq_true (List.all_eq_true.mp width _ inBoard)
    have check : (rejectRows (oneBoard rows js ms ns)).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,inBoard,hr⟩))
    exact board_chosen_full unique scope (fun _ => mark_source) thin check
  have assembled := stitch_full unique scope (fun ns hn => (near ns hn).1)
  have knows : ∀ m ∈ ms,Status (stitch (parts rows js) pick) a m := by
    intro m hm
    obtain ⟨ns,hn,belongs⟩ := cover_part (js := js) (row_label scope (mark_source hm)).2
    have mLocal := local_mark_iff.mpr ⟨hm,belongs⟩
    exact ((near ns hn).2 m mLocal).trans
      (stitch_mem_iff (fun s hs => (near s hs).1.available) hn belongs).symm
  rw [compiled,CNF.eval_append,Bool.and_eq_true_iff] at model
  have safe := globals_sound assembled knows model.1
  simpa only [boards,List.flatMap_map,Function.comp_def,stitch,pick,ms] using And.intro assembled safe

private theorem compile_from_match {rows : Names} {js ps : List Job} {table : Rows} (unique : rows.Nodup)
    (scope : InScope (rows.map rowKey) js) (full : Full (rows.map rowKey) js ps)
    (safe : Safe table ps) :
    (compiled table (observed table js) (boards rows js (observed table js))).Satisfiable := by
  let ms := observed table js
  let a (i : Nat) := ms.any (fun m => m.2 == i && ps.contains m.1)
  have status : ∀ m ∈ ms,Status ps a m := by
    intro m hm
    constructor
    · intro uses
      obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp uses
      obtain ⟨eq,here⟩ := Bool.and_eq_true_iff.mp hit
      have same := List.inj_on_of_nodup_map (marks_idx_unique table js) ht hm (beq_iff_eq.mp eq)
      exact same ▸ List.contains_iff_mem.mp here
    · intro here
      exact List.any_eq_true.mpr ⟨m,hm,by simp [here]⟩
  refine ⟨a,?_⟩
  rw [compiled,CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨globals_hold safe status,?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨b,used,h⟩ := List.mem_flatMap.mp hr
  obtain ⟨ns,hn,rfl⟩ := List.mem_map.mp used
  have rest := local_full (ns := ns) unique scope full
  have narrowStatus : ∀ m ∈ localMarks ns ms, Status (localJobs ns ps) a m := by
    intro m hm
    obtain ⟨src,reg⟩ := local_mark_iff.mp hm
    exact (status m src).trans ⟨fun on => local_jobs_iff.mpr ⟨on,reg⟩,fun on => (local_jobs_iff.mp on).1⟩
  exact (CNF.eval_eq_true_iff ..).mp (board_constraints_hold scope rest narrowStatus) _ h

private theorem rowKey_eq_local {a b : Nat} (eq : rowKey a = rowKey b) : a = b := by
  simpa [rowKey] using eq

private theorem colorKey_eq_local {a b : ChoicePair.Choice} (eq : colorKey a = colorKey b) : a = b := by
  rcases a with ⟨i,l⟩
  rcases b with ⟨j,r⟩
  simp [colorKey] at eq
  exact Prod.ext eq.1 eq.2

theorem source_sat_has_safe_match {f : Rows} (sat : f.Satisfiable) :
    ∃ ps, Full (leftRows f) (catalogue f) ps ∧ Safe (collisions f) ps := by
  obtain ⟨w,entries,links⟩ := model_for_catalogue sat
  let d (i : Fin (domains f).length) := (domains f)[i.val]
  have live (i : Fin (domains f).length) : d i ∈ domains f := List.getElem_mem i.isLt
  have row (i : Fin (domains f).length) : (d i).2 = i.val := by simp [d,domains,List.getElem_zipIdx]
  have used (i : Fin (domains f).length) : w (d i).2 ∈ (d i).1 := entries (d i) (live i)
  have tags (i : Fin (domains f).length) : ∃ t ∈ colored f,t.1 = ChoicePair.offer (d i) (w (d i).2) := by
    have member := ChoicePair.offer_mem (live i) (used i)
    have covered := ChoicePair.MatchingRelaxation.tags_cover (source f) member
    exact List.mem_map.mp covered
  choose picked occurs position using tags
  let ps := (List.finRange (domains f).length).map fun i => job (picked i)
  have rawLeft (i : Fin (domains f).length) : leftKey (job (picked i)) = rowKey (d i).2 := by
    change rowKey (picked i).1.1 = _
    rw [position i]
    rfl
  have leftUnique : Function.Injective (fun i => leftKey (job (picked i))) := by
    intro i j eq
    exact Fin.ext ((row i).symm.trans (rowKey_eq_local (by simpa only [rawLeft] using eq) |>.trans (row j)))
  have clashFree (i j : Fin (domains f).length) (apart : (d i).2 ≠ (d j).2) :
      ChoicePair.allowed (source f).2 (picked i).1 (picked j).1 = true := by
    rw [position i,position j]
    exact links (d i) (live i) (d j) (live j) apart
  have rightUnique : Function.Injective (fun i => rightKey (job (picked i))) := by
    intro i j eq
    by_contra different
    have off : (d i).2 ≠ (d j).2 := fun same =>
      different (Fin.ext ((row i).symm.trans (same.trans (row j))))
    have across : (picked i).1.1 ≠ (picked j).1.1 := by
      simpa [position i,position j,ChoicePair.offer] using off
    have same : (picked i).2 = (picked j).2 := colorKey_eq_local eq
    have rejected := (ChoicePair.MatchingRelaxation.tags_valid (source f)).incompatible
      _ (occurs i) _ (occurs j) same across
    exact Bool.false_ne_true (rejected.symm.trans (clashFree i j off))
  have full : Full (leftRows f) (catalogue f) ps := by
    refine ⟨?_,?_,?_,?_⟩
    · intro j hj
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
      exact List.mem_map_of_mem (occurs i)
    · simpa only [ps,List.map_map,Function.comp_def] using (List.nodup_finRange _).map leftUnique
    · simpa only [ps,List.map_map,Function.comp_def] using (List.nodup_finRange _).map rightUnique
    · simp [ps,left_count]
  refine ⟨ps,full,?_⟩
  intro a ha b hb off
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  have diff : (d i).2 ≠ (d j).2 := fun eq => off (by rw [rawLeft,rawLeft,eq])
  have compat := ((ChoicePair.allowed_initialized (collisions f) (pool f) _ _).mp (clashFree i j diff)).2.2
  have sign (k : Fin (domains f).length) : (picked k).1.2.2 = true := by
    obtain ⟨valid,eq⟩ := ChoiceMatching.read_zip (live k)
    have here : w (d k).2 ∈ (groups f)[(d k).2] := by rw [eq]; exact used k
    have row := List.getElem_mem (l := groups f) valid
    rw [position k]
    exact List.all_eq_true.mp (List.mem_filter.mp row).2 _ here
  have leftLit : (picked i).1.2 = ((job (picked i)).1,true) := Prod.ext rfl (sign i)
  have rightLit : (picked j).1.2 = ((job (picked j)).1,true) := Prod.ext rfl (sign j)
  rw [leftLit,rightLit,ChainMatching.Resources.table_compatible,Bool.not_eq_true'] at compat
  exact compat

theorem sparse_observation_exact {f : Rows} (legal : f.all legalRow = true)
    (width : fitsWidth (prepare f).2 = true) :
    (compiled (collisions f) (prepare f).1 (prepare f).2).Satisfiable ↔ f.Satisfiable := by
  let rows := List.range (domains f).length
  let js := catalogue f
  let ms := observed (collisions f) js
  let plan := boards rows js ms
  have sourceLeft : rows.map rowKey = leftRows f := source_left_rows f
  have scope : InScope (rows.map rowKey) js := sourceLeft.symm ▸ catalogue_scope f
  have unique : rows.Nodup := List.nodup_range
  change (compiled (collisions f) ms plan).Satisfiable ↔ f.Satisfiable
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨full,safe⟩ := matches_compile unique scope width model
    exact ⟨_,(output_model_iff legal (sourceLeft ▸ full)).mpr safe⟩
  · intro sat
    obtain ⟨ps,full,safe⟩ := source_sat_has_safe_match sat
    exact compile_from_match unique scope (sourceLeft.symm ▸ full) safe

theorem prepared_width {f : Rows} (fits : fitsWidth (prepare f).2 = true) :
    ∀ r ∈ compiled (collisions f) (prepare f).1 (prepare f).2,r.length ≤ 2 := by
  apply clauses_width _ fits
  intro b hb
  obtain ⟨ns,_,eq⟩ := List.mem_map.mp hb
  exact ⟨_,_,ns,eq.symm⟩

theorem solve_regions_sat {f : Rows} {vs : List Nat} (hit : solveRegions f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveRegions at hit
  split at hit
  next legal =>
    simp only [solveBoard] at hit
    split at hit
    next width =>
      split at hit
      next yes =>
        have sat := (TwoSAT.solve_eq_true_iff _).mp yes
        have assigned := TwoSAT.eval_assignment_of_satisfiable sat.1 sat.2
        have ⟨full,safe⟩ := matches_compile List.nodup_range (source_left_rows f |>.symm ▸ catalogue_scope f) width assigned
        have same := Option.some.inj (Option.some.inj hit)
        subst vs
        exact (output_model_iff legal (source_left_rows f ▸ full)).mpr safe
      next => simp at hit
    next => simp at hit
  next => simp at hit

theorem solve_regions_unsat {f : Rows} (hit : solveRegions f = some none) : ¬ f.Satisfiable := by
  intro sat
  unfold solveRegions at hit
  split at hit
  next legal =>
    simp only [solveBoard] at hit
    split at hit
    next width =>
      have accepted := (TwoSAT.solve_eq_true_iff _).mpr
        ⟨prepared_width width,(sparse_observation_exact legal width).mpr sat⟩
      simp [accepted] at hit
    next => simp at hit
  next => simp at hit

theorem covered_regions_decide {f : Rows} (legal : f.all legalRow = true) (width : fitsWidth (prepare f).2 = true) :
    (solveRegions f).isSome = true := by
  simp only [solveRegions,legal,ite_true,solveBoard,width]
  split <;> rfl

#print axioms prepared_width
#print axioms solve_regions_sat
#print axioms solve_regions_unsat
#print axioms covered_regions_decide

#print axioms clauses_width
#print axioms sparse_observation_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions
