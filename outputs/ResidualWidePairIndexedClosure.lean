import ResidualWidePairIndexedProbing

/-! Stop a singleton scan on the first positive cofactor. If no positive
cofactor was found, restrict the original CNF by the entailed units and
repeat only while at least one name is eliminated. -/
namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoWideBinaryClosure.Cached (Lit)
open Reification.Conditioning.UnitIndex (Cache cache inspectWith)

set_option maxHeartbeats 2050000
set_option maxRecDepth 18000

abbrev Scan := Bool × Reports
abbrev Context := Cache × CNF Nat

def firstPrefix : Reports → Reports
  | [] => []
  | r :: rs => if r.2 == some true then [r] else r :: firstPrefix rs

def keep (s : Scan) (r : Report) : Scan :=
  if s.1 then s else (r.2 == some true,s.2 ++ [r])

def examine (p : Context) (s : Scan) (q : Clause Nat) : Scan :=
  if s.1 then s else
    let answer := inspectWith p.1 (p.2,q)
    (answer == some true,s.2 ++ [(q,answer)])

def keyReports (p : Context) (qs : CNF Nat) : Reports := qs.map fun q => (q,inspectWith p.1 (p.2,q))

def scan (f : CNF Nat) : Scan :=
  let p := (cache f,f)
  (catalogue f).foldl (examine p) (false,[])

theorem firstPrefix_isPrefix (rs : Reports) : firstPrefix rs <+: rs := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    by_cases yes : r.2 == some true
    · exact ⟨rs,by simp [firstPrefix,yes]⟩
    · obtain ⟨tail,same⟩ := ih
      exact ⟨tail,by simp [firstPrefix,yes,same]⟩

theorem firstPrefix_all {rs : Reports} (noneFound : hasModel rs = false) : firstPrefix rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ⟨no,tail⟩ : (r.2 == some true) = false ∧ hasModel rs = false := by
      simpa [hasModel] using noneFound
    simp [firstPrefix,no,ih tail]

theorem firstPrefix_model (rs : Reports) : hasModel (firstPrefix rs) = hasModel rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases yes : (r.2 == some true)
    · simp [firstPrefix,hasModel,yes] at ih ⊢
      exact ih
    · simp [firstPrefix,hasModel,yes]

theorem fold_keep (rs : Reports) (s : Scan) :
    rs.foldl keep s = if s.1 then s else (hasModel rs,s.2 ++ firstPrefix rs) := by
  induction rs generalizing s with
  | nil => rcases s with ⟨b,rs⟩; cases b <;> simp [hasModel,firstPrefix]
  | cons r rs ih =>
    rcases s with ⟨halt,seen⟩
    cases halt
    · cases result : (r.2 == some true)
      · rw [List.foldl_cons,keep,ih]
        simp [firstPrefix,hasModel,result,List.append_assoc]
      · rw [List.foldl_cons,keep,ih]
        simp [firstPrefix,hasModel,result]
    · rw [List.foldl_cons,keep,ih]
      simp

private theorem examine_as_keep (p : Context) (s : Scan) (q : Clause Nat) :
    examine p s q = keep s (q,inspectWith p.1 (p.2,q)) := by
  cases s.1 <;> rfl

theorem scan_prefix (p : Context) (qs : CNF Nat) :
    qs.foldl (examine p) (false,[]) = (hasModel (keyReports p qs),firstPrefix (keyReports p qs)) := by
  have same : examine p = fun s q => keep s (q,inspectWith p.1 (p.2,q)) := funext fun s => funext (examine_as_keep p s)
  rw [same,← List.foldl_map]
  exact fold_keep _ _

theorem scan_exact (f : CNF Nat) : scan f = (hasModel (report f),firstPrefix (report f)) :=
  scan_prefix (cache f,f) (catalogue f)

theorem scan_keeps_verdict (f : CNF Nat) : afterReport f (scan f).2 = tryBatch f := by
  rw [scan_exact]
  cases pos : hasModel (report f)
  · simp [firstPrefix_all pos,tryBatch]
  · simp [afterReport,firstPrefix_model,pos,tryBatch]

def pins (rs : Reports) : Clause Nat := (units rs).map fun q => q.headD (0,false)

private theorem pinned_unit {f : CNF Nat} {l : Lit} (listed : l ∈ pins (report f)) : [l] ∈ units (report f) := by
  obtain ⟨q,used,head⟩ := List.mem_map.mp listed
  have size := learned_units f q used
  rcases q with _ | ⟨m,_ | ⟨x,xs⟩⟩
  · simp at size
  · have eq : m = l := head
    exact eq ▸ used
  · simp at size

private theorem pinned_name {f : CNF Nat} {l : Lit} (listed : l ∈ pins (report f)) : l.1 ∈ f.vars := by
  obtain ⟨r,used,shape⟩ := List.mem_map.mp (pinned_unit listed)
  have offered : [l] ∈ catalogue f := shape ▸ (report_exact.mp (List.mem_filter.mp used).1).1
  obtain ⟨m,seen,same⟩ := List.mem_map.mp offered
  have eq : m = l := List.mem_singleton.mp (same ▸ List.mem_cons_self)
  exact (GuardImplicationTable.vertices_mem f m).mp seen |> fun hit => eq ▸ hit

private theorem respects_pins {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    ∀ l ∈ pins (report f), a l.1 = l.2 := by
  intro l used
  have law := unit_sound (pinned_unit used) model
  simpa [Clause.eval_cons,Literal.eval_eq_true_iff] using law

private theorem same_assignment (a : Nat → Bool) (ps : Clause Nat) (holds : ∀ l ∈ ps,a l.1 = l.2) :
    CNF.applyAssignList ps a = a := by
  induction ps with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.applyAssignList_cons,ih (fun q listed => holds q (List.mem_cons_of_mem _ listed)),
      ← holds l List.mem_cons_self,Function.update_eq_self]

theorem contraction_exact (f : CNF Nat) : (f.restrictList (pins (report f))).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(CNF.eval_restrictList ..).symm.trans model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,by rw [CNF.eval_restrictList,same_assignment a _ (respects_pins model),model]⟩

private theorem numVars_restrictList_le (f : CNF Nat) (ps : Clause Nat) :
    (f.restrictList ps).numVars ≤ f.numVars := by
  induction ps generalizing f with
  | nil => exact Nat.le_refl _
  | cons l ls ih => exact (ih (f.restrict l.1 l.2)).trans (CNF.numVars_restrict_le f l.1 l.2)

theorem contraction_shrinks {f : CNF Nat} (notEmpty : (pins (report f)).isEmpty = false) :
    (f.restrictList (pins (report f))).numVars < f.numVars := by
  cases eq : pins (report f) with
  | nil => simp [eq] at notEmpty
  | cons l ls =>
    have used : l ∈ pins (report f) := eq.symm ▸ List.mem_cons_self
    rw [CNF.restrictList_cons]
    exact (numVars_restrictList_le (f.restrict l.1 l.2) ls).trans_lt (CNF.numVars_restrict_lt (pinned_name used))

abbrev State := Bool × Option Bool × CNF Nat

def start (f : CNF Nat) : State := (false,none,f)

def afterScan (f : CNF Nat) (s : Scan) : State :=
  if s.1 then (true,some true,f)
  else let ps := pins s.2
       if ps.isEmpty then (true,none,f) else (false,none,f.restrictList ps)

def round (f : CNF Nat) : State :=
  match Capacity.inspect f with
  | some b => (true,some b,f)
  | none => afterScan f (scan f)

def tick (s : State) : State := if s.1 then s else round s.2.2

def run (f : CNF Nat) (i : Nat) : State := (tick^[i]) (start f)

def finish (f : CNF Nat) : State := run f (f.numVars + 1)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (finish f).2.1.orElse fun _ => IndexedProbing.decideCNF k cap f

theorem round_cases (f : CNF Nat) :
    (∃ b, round f = (true,some b,f) ∧ (b = true ↔ f.Satisfiable)) ∨
      round f = (true,none,f) ∨
      (round f = (false,none,f.restrictList (pins (report f))) ∧ (pins (report f)).isEmpty = false) := by
  cases direct : Capacity.inspect f with
  | some b => exact .inl ⟨b,by simp [round,direct],Capacity.inspect_exact direct⟩
  | none =>
    rw [round,direct]
    cases hit : hasModel (report f) with
    | true => exact .inl ⟨true,by simp [afterScan,scan_exact,hit],fun _ => positive_sound hit,fun _ => rfl⟩
    | false =>
      have whole := firstPrefix_all hit
      cases empty : (pins (report f)).isEmpty with
      | true => exact .inr (.inl (by simp [afterScan,scan_exact,hit,whole,empty]))
      | false => exact .inr (.inr ⟨by simp [afterScan,scan_exact,hit,whole,empty],rfl⟩)

theorem round_residual_exact (f : CNF Nat) : (round f).2.2.Satisfiable ↔ f.Satisfiable := by
  rcases round_cases f with ⟨b,eq,_⟩ | eq | ⟨eq,_⟩
  · rw [eq]
  · rw [eq]
  · rw [eq]
    exact contraction_exact f

theorem round_verdict_exact {f : CNF Nat} {b : Bool} (hit : (round f).2.1 = some b) : b = true ↔ f.Satisfiable := by
  rcases round_cases f with ⟨a,eq,verdict⟩ | eq | ⟨eq,_⟩
  · have same : a = b := by simpa [eq] using hit
    exact same ▸ verdict
  · simp [eq] at hit
  · simp [eq] at hit

theorem round_shrinks {f : CNF Nat} (active : (round f).1 = false) : (round f).2.2.numVars < f.numVars := by
  rcases round_cases f with ⟨b,eq,_⟩ | eq | ⟨eq,next⟩
  · simp [eq] at active
  · simp [eq] at active
  · rw [eq]
    exact contraction_shrinks next

theorem run_exact (f : CNF Nat) (i : Nat) :
    ((run f i).2.2.Satisfiable ↔ f.Satisfiable) ∧
      ∀ b, (run f i).2.1 = some b → (b = true ↔ f.Satisfiable) := by
  induction i with
  | zero => simp [run,start]
  | succ i ih =>
    rw [run,Function.iterate_succ_apply']
    change (((tick (run f i)).2.2.Satisfiable ↔ f.Satisfiable) ∧
      ∀ b, (tick (run f i)).2.1 = some b → (b = true ↔ f.Satisfiable))
    by_cases done : (run f i).1 = true
    · simpa [tick,done] using ih
    · simp only [tick,done]
      exact ⟨(round_residual_exact _).trans ih.1,fun _ hit => (round_verdict_exact hit).trans ih.1⟩

theorem run_rank (f : CNF Nat) (i : Nat) (active : (run f i).1 = false) :
    (run f i).2.2.numVars + i ≤ f.numVars := by
  induction i with
  | zero => simp [run,start]
  | succ i ih =>
    have eq : run f (i+1) = tick (run f i) := Function.iterate_succ_apply' ..
    have live : (run f i).1 = false := Bool.eq_false_iff.mpr (fun done => by simp [eq,tick,done] at active)
    simp [eq,tick,live] at active ⊢
    have shrank := round_shrinks active
    have bound := ih live
    omega

theorem finish_stops (f : CNF Nat) : (finish f).1 = true := by
  apply Bool.eq_true_of_not_eq_false
  intro active
  have bound := run_rank f (f.numVars + 1) active
  omega

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases done : (finish f).2.1 with
  | none => exact IndexedProbing.decideCNF_exact (by simpa [decideCNF,done] using hit)
  | some v =>
    have eq : v = b := by simpa [decideCNF,done] using hit
    exact (run_exact f _).2 b (done.trans (congrArg some eq))

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (prior : IndexedProbing.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases done : (finish f).2.1 with
  | none => simpa [decideCNF,done] using prior
  | some v =>
    have same := Bool.eq_iff_iff.mpr (((run_exact f _).2 v done).trans (IndexedProbing.decideCNF_exact prior).symm)
    simp [decideCNF,done,same]

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure
