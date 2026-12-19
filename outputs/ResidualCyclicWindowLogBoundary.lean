import ResidualCyclicWindowDegreeGuidance
import ResidualSameScopeNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorSolve

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent cycleProbe proposed)
open CanonicalResidual.SameScopeTrim (value)
open Cslib.BitString (enumList mem_enumList)

local notation "rowBudget" => CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.budget

set_option maxRecDepth 22500
set_option maxHeartbeats 16500000

abbrev BoundaryJob := List Nat × Formula × Formula
abbrev ReadyBoundary := List Nat × Formula × List (List Bool)

def mandatoryScope (f : Formula) : List Nat := (highDegrees f).map Prod.fst

def boundarySplit (f : Formula) (xs : List Nat) : BoundaryJob :=
  (xs,f.filter (supportedBy xs),f.filter (fun r => !(supportedBy xs r)))

def forcedSplit (f : Formula) : BoundaryJob := boundarySplit f (mandatoryScope f)

def logLimit (f : Formula) : Nat := 2 * rowBudget f

def boundedWords (f : Formula) (xs : List Nat) : List (List Bool) :=
  enumList (min xs.length (logLimit f))

def admissible (f : Formula) (job : BoundaryJob) : List (List Bool) :=
  (boundedWords f job.1).filter (fun bits => job.2.1.eval (value job.1 bits))

def boundaryPins (xs : List Nat) (bits : List Bool) : Clause Nat :=
  xs.map (fun v => (v,value xs bits v))

def inspectLog (ready : ReadyBoundary) (order : List Nat) : Option Bool :=
  if valid ready.2.1 order then
    let bank := prepare ready.2.1 order
    some (ready.2.2.any (fun bits => acceptsPins bank (boundaryPins ready.1 bits)))
  else none

def runAllowed (ready : ReadyBoundary) : Option Bool :=
  if ready.2.2.isEmpty then some false
  else (proposed ready.2.1).findSome? (inspectLog ready)

def runBoundary (f : Formula) (job : BoundaryJob) : Option Bool :=
  if job.1.length ≤ logLimit f then
    runAllowed (job.1,job.2.2,admissible f job)
  else none

def logBoundaryProbe (f : Formula) : Option Bool := runBoundary f (forcedSplit f)

theorem boundedWords_count (f : Formula) (xs : List Nat) : (boundedWords f xs).length ≤ (f.length+1)^2 := by
  rw [boundedWords,Cslib.BitString.length_enumList]
  have limit : 2 ^ rowBudget f ≤ f.length + 1 :=
    CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor.budget_power f
  calc
    _ ≤ 2 ^ logLimit f := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
    _ = (2 ^ rowBudget f)^2 := by rw [logLimit,Nat.mul_comm 2,pow_mul]
    _ ≤ (f.length+1)^2 := Nat.pow_le_pow_left limit 2

private theorem admissible_iff {f : Formula} {job : BoundaryJob} {bits : List Bool}
    (short : job.1.length ≤ logLimit f) :
    bits ∈ admissible f job ↔ bits.length = job.1.length ∧ job.2.1.eval (value job.1 bits) = true := by
  simp only [admissible,List.mem_filter,boundedWords,min_eq_left short,mem_enumList]

private theorem value_from_model {xs : List Nat} (a : Nat → Bool) {v : Nat} (used : v ∈ xs) :
    value xs (xs.map a) v = a v := by
  simp [value,List.idxOf_lt_length_iff.mpr used]

private def BoundaryFits (job : BoundaryJob) : Prop :=
  ∀ r ∈ job.2.1, supportedBy job.1 r = true

private theorem group_eval_congr {job : BoundaryJob} (fit : BoundaryFits job)
    {a b : Nat → Bool} (agree : ∀ v ∈ job.1, a v = b v) : job.2.1.eval a = job.2.1.eval b := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp hv
  exact agree v (List.contains_iff_mem.mp (List.all_eq_true.mp (fit r hr) (v,s) hs))

private theorem model_word {f : Formula} {job : BoundaryJob} (short : job.1.length ≤ logLimit f)
    (fit : BoundaryFits job) {a : Nat → Bool} (model : job.2.1.eval a = true) :
    job.1.map a ∈ admissible f job := by
  apply (admissible_iff short).mpr
  refine ⟨List.length_map a,?_⟩
  rw [group_eval_congr (a := value job.1 (job.1.map a)) (b := a) fit (fun _ => value_from_model a)]
  exact model

theorem boundary_word_exact {job : BoundaryJob} {order : List Nat} (ready : valid job.2.2 order = true)
    (fit : BoundaryFits job) (bits : List Bool) :
    (job.2.1.eval (value job.1 bits) = true ∧
      acceptsPins (prepare job.2.2 order) (boundaryPins job.1 bits) = true) ↔
      ∃ a : Nat → Bool, CNF.eval a (job.2.1 ++ job.2.2) = true ∧
        ∀ v ∈ job.1, a v = value job.1 bits v := by
  rw [acceptsPins_exact ready]
  constructor
  · rintro ⟨groupModel,a,coreModel,selected⟩
    let b (v : Nat) := if v ∈ job.1 then value job.1 bits v else a v
    have agreement (v : Nat) (used : v ∈ job.1) : b v = value job.1 bits v := by simp [b,used]
    have groupYes : job.2.1.eval b = true :=
      (group_eval_congr fit agreement).trans groupModel
    have coreYes : job.2.2.eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      rw [Clause.eval_congr (fun l hl => ?_)]
      · exact (CNF.eval_eq_true_iff ..).mp coreModel r hr
      · by_cases live : l.1 ∈ job.1
        · have fixed : a l.1 = value job.1 bits l.1 :=
            selected (l.1,value job.1 bits l.1) (List.mem_map_of_mem live) (covered_name (l := l) ready hr hl)
          simp [b,live,fixed]
        · simp [b,live]
    exact ⟨b,by rw [CNF.eval_append]; exact Bool.and_eq_true_iff.mpr ⟨groupYes,coreYes⟩,agreement⟩
  · rintro ⟨a,model,agrees⟩
    rw [CNF.eval_append] at model
    obtain ⟨groupModel,coreModel⟩ := Bool.and_eq_true_iff.mp model
    refine ⟨(group_eval_congr fit agrees).symm.trans groupModel,a,coreModel,?_⟩
    intro l listed _
    obtain ⟨v,used,rfl⟩ := List.mem_map.mp listed
    exact agrees v used

private theorem table_exact {f : Formula} {job : BoundaryJob} {order : List Nat}
    (short : job.1.length ≤ logLimit f) (ready : valid job.2.2 order = true) (fit : BoundaryFits job) :
    (admissible f job).any (fun bits => acceptsPins (prepare job.2.2 order) (boundaryPins job.1 bits)) = true ↔
      CNF.Satisfiable (job.2.1 ++ job.2.2) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨bits,available,pass⟩
    obtain ⟨a,yes,_⟩ := (boundary_word_exact ready fit bits).mp
      ⟨((admissible_iff short).mp available).2,pass⟩
    exact ⟨a,yes⟩
  · rintro ⟨a,yes⟩
    have localYes := (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using yes)).1
    let bits := job.1.map a
    have available : bits ∈ admissible f job := model_word short fit localYes
    exact ⟨bits,available,((boundary_word_exact ready fit bits).mpr
      ⟨a,yes,(fun _ used => (value_from_model a used).symm)⟩).2⟩

private theorem inspect_log_exact {f : Formula} {job : BoundaryJob} {order : List Nat} {b : Bool}
    (short : job.1.length ≤ logLimit f) (fit : BoundaryFits job)
    (found : inspectLog (job.1,job.2.2,admissible f job) order = some b) :
    b = true ↔ CNF.Satisfiable (job.2.1 ++ job.2.2) := by
  unfold inspectLog at found
  split at found
  · rename_i ready
    exact (Option.some.inj found) ▸ table_exact short ready fit
  · cases found

theorem runBoundary_exact {f : Formula} {job : BoundaryJob} {b : Bool} (fit : BoundaryFits job)
    (found : runBoundary f job = some b) : b = true ↔ CNF.Satisfiable (job.2.1 ++ job.2.2) := by
  unfold runBoundary at found
  split at found
  · rename_i short
    unfold runAllowed at found
    split at found
    · rename_i empty
      have falseAnswer : b = false := (Option.some.inj found).symm
      rw [falseAnswer]
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨a,yes⟩
        rw [CNF.eval_append] at yes
        have listed := model_word short fit (Bool.and_eq_true_iff.mp yes).1
        have absent : admissible f job = [] := List.isEmpty_iff.mp empty
        rw [absent] at listed
        exact (List.not_mem_nil listed).elim
    · obtain ⟨order,_,picked⟩ := first_some found
      exact inspect_log_exact short fit picked
  · cases found

theorem logBoundaryProbe_exact {f : Formula} {b : Bool} (found : logBoundaryProbe f = some b) :
    b = true ↔ f.Satisfiable := by
  have fit : BoundaryFits (forcedSplit f) := fun _ used => (List.mem_filter.mp used).2
  exact (runBoundary_exact fit found).trans
    (exists_congr (fun a => by
      change CNF.eval a (f.filter (supportedBy (mandatoryScope f)) ++
        f.filter (fun r => !(supportedBy (mandatoryScope f) r))) = true ↔ _
      rw [partition_eval]))

private theorem matching_orders (ready : ReadyBoundary) :
    (∃ b, (proposed ready.2.1).findSome? (inspectLog ready) = some b) ↔
      ∃ b, cycleProbe ready.2.1 = some b := by
  unfold cycleProbe
  rw [first_exists,first_exists]
  apply exists_congr
  intro order
  apply and_congr_right
  intro _
  cases check : valid ready.2.1 order <;> simp [inspectLog,inspect,check]

theorem logBoundaryProbe_scope (f : Formula) :
    (∃ b, logBoundaryProbe f = some b) ↔
      (mandatoryScope f).length ≤ logLimit f ∧
        ((admissible f (forcedSplit f)).isEmpty = true ∨ ∃ b, cycleProbe (forcedSplit f).2.2 = some b) := by
  unfold logBoundaryProbe runBoundary
  change (∃ b, (if (mandatoryScope f).length ≤ logLimit f then
    runAllowed ((forcedSplit f).1,(forcedSplit f).2.2,admissible f (forcedSplit f))
    else none) = some b) ↔ _
  by_cases short : (mandatoryScope f).length ≤ logLimit f
  · simp only [short,ite_true,true_and]
    unfold runAllowed
    cases empty : (admissible f (forcedSplit f)).isEmpty
    · simpa only [empty,Bool.false_eq_true,ite_false,false_or] using
        matching_orders ((forcedSplit f).1,(forcedSplit f).2.2,admissible f (forcedSplit f))
    · simp
  · simp [short]

theorem mandatoryScope_required {f : Formula} {xs : List Nat} {answer : Bool}
    (found : cycleProbe (boundarySplit f xs).2.2 = some answer) : mandatoryScope f ⊆ xs := by
  obtain ⟨order,_,verdict⟩ := first_some found
  unfold inspect at verdict
  split at verdict
  · rename_i ready
    intro u used
    have hot : 6 < (neighborNames f u).length := by
      have listed : u ∈ (highDegrees f).map Prod.fst := used
      rw [high_names] at listed
      exact of_decide_eq_true (List.mem_filter.mp listed).2
    by_contra outside
    have nd : (neighborNames f u).Nodup := (CNF.nodup_distinctVars f).filter _
    have keep (v : Nat) (seen : v ∈ neighborNames f u) :
        adjacent (boundarySplit f xs).2.2 u v = true := by
      change adjacent (f.filter (fun r => !(supportedBy xs r))) u v = true
      rw [neighbor_outside_support (Or.inl outside)]
      exact (List.mem_filter.mp seen).2
    exact (Nat.not_le_of_lt hot) (valid_neighbor_bound ready nd keep)
  · cases verdict

theorem logBoundaryProbe_layout_total {f : Formula} {n : Nat} {ren : Nat ↪ Nat}
    (short : (mandatoryScope f).length ≤ logLimit f)
    (layout : CommonNeighbors.Layout n ren (forcedSplit f).2.2) : ∃ b, logBoundaryProbe f = some b :=
  (logBoundaryProbe_scope f).mpr ⟨short,Or.inr (CommonNeighbors.cycleProbe_layout_total layout)⟩

#print axioms boundedWords_count
#print axioms boundary_word_exact
#print axioms runBoundary_exact
#print axioms logBoundaryProbe_exact
#print axioms logBoundaryProbe_scope
#print axioms mandatoryScope_required
#print axioms logBoundaryProbe_layout_total

end CanonicalResidual.SettledCutBarriers.CyclicWindow
