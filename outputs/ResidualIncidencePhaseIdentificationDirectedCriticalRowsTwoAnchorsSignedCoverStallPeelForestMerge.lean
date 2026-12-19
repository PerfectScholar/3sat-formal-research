import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest
  (Edge Labels Potential edgeBit Linked Realizes Forest greedyTree keepEdge forestCheck
   greedyTree_spans forest_nodup forestCheck_exact add_free_edge linked_labels_agree)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)
open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

abbrev Phase := Nat × Bool
abbrev Cell := Nat × Phase
abbrev Table := List Cell

def read (t : Table) (v : Nat) : Phase := (t.lookup v).getD (v,false)

def initial (names : List Nat) : Table := names.map fun v => (v,v,false)

def shift (target source : Nat) (offset : Bool) (p : Phase) : Phase :=
  if p.1 = source then (target,p.2 ^^ offset) else p

def merge (t : Table) (target source : Nat) (offset : Bool) : Table :=
  t.map fun cell => (cell.1,shift target source offset cell.2)

def delta (p q : Phase) (want : Bool) : Bool := (p.2 ^^ q.2) ^^ want

def step (t : Table) (e : Edge) (want : Bool) : Table :=
  let u := read t e.1
  let v := read t e.2
  if u.1 = v.1 then t
  else if u.1 ≤ v.1 then merge t u.1 v.1 (delta u v want)
  else merge t v.1 u.1 (delta v u want)

def compile (names : List Nat) (es : List Edge) (stamp : Labels) : Table :=
  es.foldr (fun e t => step t e (stamp e)) (initial names)

def Domain (t : Table) (names : List Nat) : Prop := t.map Prod.fst = names

def Covers (names : List Nat) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 ∈ names ∧ e.2 ∈ names

def Coherent (t : Table) (names : List Nat) (a : Potential) : Prop :=
  ∃ phase : Nat → Bool, ∀ v ∈ names, a v = ((read t v).2 ^^ phase (read t v).1)

theorem initial_domain (names : List Nat) : Domain (initial names) names := by
  simp [Domain,initial,List.map_map,Function.comp_def]

theorem initial_read (names : List Nat) (v : Nat) : read (initial names) v = (v,false) := by
  induction names with
  | nil => rfl
  | cons x xs ih =>
    by_cases same : v = x
    · subst x
      simp [read,initial]
    · simpa [read,initial,List.lookup_cons,beq_false_of_ne same] using ih

theorem initial_coherent (names : List Nat) (a : Potential) : Coherent (initial names) names a := by
  exact ⟨a,fun v _ => by simp [initial_read]⟩

theorem merge_domain {t : Table} (h : Domain t names) (target source : Nat) (b : Bool) :
    Domain (merge t target source b) names := by
  simpa [Domain,merge,List.map_map,Function.comp_def] using h

theorem step_domain {t : Table} (h : Domain t names) (e : Edge) (want : Bool) :
    Domain (step t e want) names := by
  dsimp only [step]
  split
  · exact h
  · split <;> exact merge_domain h .. 

private theorem lookup_present {t : Table} {v : Nat} (used : v ∈ t.map Prod.fst) :
    ∃ ph, t.lookup v = some ph := by
  induction t with
  | nil => simp at used
  | cons cell rest ih =>
    obtain ⟨key,phase⟩ := cell
    rcases List.mem_cons.mp used with first | tail
    · exact ⟨phase,by simp [first]⟩
    · by_cases same : v = key
      · exact ⟨phase,by simp [same]⟩
      · obtain ⟨ph,hit⟩ := ih tail
        exact ⟨ph,by simpa [List.lookup_cons,beq_false_of_ne same] using hit⟩

private theorem lookup_merge (t : Table) (v target source : Nat) (offset : Bool) :
    (merge t target source offset).lookup v = (t.lookup v).map (shift target source offset) := by
  induction t with
  | nil => rfl
  | cons cell tail ih =>
    obtain ⟨key,phase⟩ := cell
    by_cases same : v = key
    · simp [merge,same]
    · simpa [merge,List.lookup_cons,beq_false_of_ne same] using ih

theorem read_merge {t : Table} {v target source : Nat} {offset : Bool}
    (h : Domain t names) (used : v ∈ names) :
    read (merge t target source offset) v = shift target source offset (read t v) := by
  obtain ⟨ph,hit⟩ := lookup_present (show v ∈ t.map Prod.fst from h.symm ▸ used)
  simp [read,lookup_merge,hit]

private theorem voltage_merge (p q want phase : Bool) :
    ((p ^^ phase) ^^ ((q ^^ ((p ^^ q) ^^ want)) ^^ phase)) = want := by decide +revert

private theorem voltage_phase (p q u v want : Bool)
    (fit : ((p ^^ u) ^^ (q ^^ v)) = want) : v = (((p ^^ q) ^^ want) ^^ u) := by decide +revert

private theorem voltage_same (p q phase : Bool) :
    ((p ^^ phase) ^^ (q ^^ phase)) = (p ^^ q) := by decide +revert

theorem coherent_merge {t : Table} {e : Edge} {want : Bool} {a : Potential}
    (key : Domain t names) (first : e.1 ∈ names) (second : e.2 ∈ names)
    (separate : (read t e.1).1 ≠ (read t e.2).1) :
    Coherent (merge t (read t e.1).1 (read t e.2).1 (delta (read t e.1) (read t e.2) want))
      names a ↔ Coherent t names a ∧ edgeBit a e = want := by
  let u := read t e.1
  let v := read t e.2
  let offset := delta u v want
  let out := merge t u.1 v.1 offset
  change Coherent out names a ↔ _
  have readAt (x : Nat) (hx : x ∈ names) : read out x = shift u.1 v.1 offset (read t x) :=
    read_merge key hx
  have firstAt : read out e.1 = u := by
    rw [readAt _ first]
    change shift u.1 v.1 offset u = u
    exact ite_eq_right separate
  have secondAt : read out e.2 = (u.1,v.2 ^^ offset) := by
    rw [readAt _ second]
    change shift u.1 v.1 offset v = _
    exact ite_eq_left rfl
  constructor
  · rintro ⟨phase,model⟩
    refine ⟨⟨fun root => if root = v.1 then offset ^^ phase u.1 else phase root,?_⟩,?_⟩
    · intro x hx
      have same := model x hx
      rw [readAt x hx] at same
      by_cases moves : (read t x).1 = v.1
      · simpa only [shift,ite_eq_left moves,Bool.xor_assoc] using same
      · simpa only [shift,ite_eq_right moves] using same
    · have h₁ := model e.1 first
      have h₂ := model e.2 second
      rw [firstAt] at h₁
      rw [secondAt] at h₂
      rw [edgeBit,h₁,h₂]
      exact voltage_merge u.2 v.2 want (phase u.1)
  · rintro ⟨⟨phase,model⟩,fit⟩
    refine ⟨phase,?_⟩
    have fits : phase v.1 = (offset ^^ phase u.1) := by
      apply voltage_phase _ _ _ _ want
      rw [← model e.1 first,← model e.2 second]
      exact fit
    intro x hx
    have same := model x hx
    rw [readAt x hx]
    by_cases moves : (read t x).1 = v.1
    · rw [shift,ite_eq_left moves]
      simpa only [moves,fits,Bool.xor_assoc] using same
    · simpa only [shift,ite_eq_right moves] using same

theorem step_exact {t : Table} {e : Edge} {want : Bool} {a : Potential}
    (key : Domain t names) (first : e.1 ∈ names) (second : e.2 ∈ names)
    (separate : (read t e.1).1 ≠ (read t e.2).1) :
    Coherent (step t e want) names a ↔ Coherent t names a ∧ edgeBit a e = want := by
  unfold step
  rw [ite_eq_right separate]
  split
  · exact coherent_merge key first second separate
  · have opposite := coherent_merge (e := (e.2,e.1)) (want := want) (a := a) key second first separate.symm
    simpa only [edgeBit,Bool.xor_comm] using opposite

theorem coherent_voltage {t : Table} {e : Edge} {a : Potential}
    (valid : Coherent t names a) (first : e.1 ∈ names) (second : e.2 ∈ names)
    (same : (read t e.1).1 = (read t e.2).1) :
    edgeBit a e = ((read t e.1).2 ^^ (read t e.2).2) := by
  obtain ⟨h,model⟩ := valid
  rw [edgeBit,model _ first,model _ second,same,voltage_same]

theorem coherent_live (t : Table) (names : List Nat) :
    Coherent t names (fun v => (read t v).2) :=
  ⟨fun _ => false,fun _ _ => by simp⟩

theorem coherent_free {t : Table} {e : Edge} (separate : (read t e.1).1 ≠ (read t e.2).1)
    (names : List Nat) (want : Bool) : ∃ a, Coherent t names a ∧ edgeBit a e = want := by
  let h : Nat → Bool := fun root => if root = (read t e.2).1 then delta (read t e.1) (read t e.2) want else false
  let a : Potential := fun k => (read t k).2 ^^ h (read t k).1
  refine ⟨a,⟨h,fun _ _ => rfl⟩,?_⟩
  rw [edgeBit]
  change (((read t e.1).2 ^^ h (read t e.1).1) ^^ ((read t e.2).2 ^^ h (read t e.2).1)) = want
  have leftBit : h (read t e.1).1 = false := ite_eq_right separate
  have rightBit : h (read t e.2).1 = delta (read t e.1) (read t e.2) want := ite_eq_left rfl
  rw [leftBit,rightBit]
  simpa only [Bool.xor_false,delta] using voltage_merge (read t e.1).2 (read t e.2).2 want false

#print axioms read_merge
#print axioms step_exact
#print axioms coherent_voltage
#print axioms coherent_free

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge
