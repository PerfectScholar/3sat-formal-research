import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestMergeEntry
import ResidualBinaryTorsoTwoCutNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort

open Cslib.Logic.PL Cslib.Complexity
open BinaryTorsoPath.TwoCut (Pins Bits Query admits)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000
attribute [local irreducible] frame imprint Peel.code

abbrev Profile := Option (Option Bool)

def portRow (v : Nat) : Clause' := [(v,true),(v,false)]

def padded (q : Query) : Rows := portRow q.2.1 :: portRow q.2.2 :: q.1

def profileAt (t : Table) (p : Pins) : Profile :=
  let u := read t p.1
  let v := read t p.2
  if u.1 = v.1 then some (some (u.2 ^^ v.2)) else some none

def summarize (q : Query) : Profile :=
  let input := imprint (padded q)
  let t := table input
  if (flags input t).isEmpty then profileAt t q.2 else none

def phaseOK (p : Profile) (b : Bits) : Bool :=
  p.elim false fun r => r.elim true fun x => (b.1 ^^ b.2) == x

theorem code_pad (q : Query) (a : Nat → Bool) :
    (Peel.code (padded q)).eval a = true ↔ (Peel.code q.1).eval a = true := by
  have port (v : Nat) : (Peel.rowCode (portRow v)).eval a = true := by
    cases h : a v <;> simp [portRow,Peel.rowCode,Peel.partner,Peel.pairRows,CNF.eval_cons,
      Clause.eval_cons,Literal.eval,Std.Sat.Literal.negate,h]
  constructor
  · intro h
    apply Peel.Fixed.code_rows.mpr
    intro r used
    exact Peel.Fixed.code_rows.mp h r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ used))
  · intro h
    apply Peel.Fixed.code_rows.mpr
    intro r used
    rcases List.mem_cons.mp used with what | rest
    · subst r
      exact port _
    rcases List.mem_cons.mp rest with what | rest
    · subst r
      exact port _
    · exact Peel.Fixed.code_rows.mp h r rest

theorem code_frame {f : Rows} {a : Nat → Bool} (h : (Peel.code f).eval a = true) :
    (frame (imprint f)).eval a = true := by
  apply (frame_exact ..).mpr
  intro e used
  obtain ⟨p,hit⟩ := findPair_exists ((basis (imprint f)).subset.subset used)
  obtain ⟨r,hr,key⟩ := findPair_from_source hit
  have right : (Peel.pairRows p.1 p.2).eval a = true := by
    rw [← endpoint_code key]
    exact Peel.Fixed.code_rows.mp h r hr
  simp only [labels,hit,Option.map_some,Option.getD_some]
  simpa only [(findPair_spec hit).2] using (pair_exact p a).mp right

private abbrev oracle (f : Rows) :=
  _root_.CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (frame (imprint f))

theorem clean_iff_code (f : Rows) : (fastBad f).isEmpty = true ↔ (Peel.code f).Satisfiable := by
  rw [fastBad_exact,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · intro clean
    obtain ⟨a,valid⟩ := frame_live (imprint f)
    refine ⟨a,Peel.Fixed.code_rows.mpr ?_⟩
    intro r hr
    by_cases ok : passes (oracle f) (endpoints r) = true
    · exact passes_all hr ok valid
    · exact (clean r (mark_exact.mpr ⟨hr,Bool.eq_false_of_not_eq_true ok⟩)).elim
  · rintro ⟨a,codeOK⟩ r flagged
    obtain ⟨hr,failed⟩ := mark_exact.mp flagged
    have localOK := Peel.Fixed.code_rows.mp codeOK r hr
    cases h : endpoints r with
    | none =>
      rw [no_endpoint_code h] at localOK
      simp [CNF.eval_cons] at localOK
    | some p =>
      rw [h] at failed
      have pairOK : (Peel.pairRows p.1 p.2).eval a = true := by
        rw [← endpoint_code h]
        exact localOK
      exact Bool.false_ne_true (failed.symm.trans (passes_exact.mpr ⟨a,code_frame codeOK,pairOK⟩))

theorem clean_frame_models {f : Rows} (clean : (fastBad f).isEmpty = true) (a : Nat → Bool) :
    (Peel.code f).eval a = true ↔ (frame (imprint f)).eval a = true := by
  refine ⟨code_frame,fun valid => Peel.Fixed.code_rows.mpr ?_⟩
  intro r hr
  by_cases ok : passes (oracle f) (endpoints r) = true
  · exact passes_all hr ok valid
  · have notUsed := List.eq_nil_iff_forall_not_mem.mp (List.isEmpty_iff.mp clean)
    have failed : r ∈ fastBad f := by
      rw [fastBad_exact]
      exact mark_exact.mpr ⟨hr,Bool.eq_false_of_not_eq_true ok⟩
    exact (notUsed r failed).elim

theorem port_names (q : Query) :
    q.2.1 ∈ endpointNames (edges (imprint (padded q))) ∧
    q.2.2 ∈ endpointNames (edges (imprint (padded q))) := by
  have on (v : Nat) (used : portRow v ∈ padded q) : v ∈ endpointNames (edges (imprint (padded q))) := by
    have hit : endpoints (portRow v) = some ((v,true),(v,false)) := rfl
    exact (endpointNames_covers _ _ (source_edge used hit)).1
  exact ⟨on _ List.mem_cons_self,on _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem recover_first (x b : Bool) : (x ^^ (b ^^ x)) = b := by decide +revert

private theorem recover_second (x y u v : Bool)
    (h : (u ^^ v) = (x ^^ y)) : (y ^^ (u ^^ x)) = v := by decide +revert

theorem profileAt_exact {t : Table} {names : List Nat} {p : Pins} (b : Bits)
    (first : p.1 ∈ names) (second : p.2 ∈ names) :
    phaseOK (profileAt t p) b = true ↔ ∃ a, Coherent t names a ∧ a p.1 = b.1 ∧ a p.2 = b.2 := by
  let u := read t p.1
  let v := read t p.2
  let phi (r : Nat) : Bool := if r = u.1 then b.1 ^^ u.2 else if r = v.1 then b.2 ^^ v.2 else false
  let a (w : Nat) := (read t w).2 ^^ phi (read t w).1
  have live : Coherent t names a := ⟨phi,fun _ _ => rfl⟩
  have firstBit : a p.1 = b.1 := by
    have atU : phi u.1 = (b.1 ^^ u.2) := ite_eq_left rfl
    change (u.2 ^^ phi u.1) = b.1
    rw [atU,recover_first]
  by_cases same : u.1 = v.1
  · have formula : profileAt t p = some (some (u.2 ^^ v.2)) := ite_eq_left same
    rw [formula]
    constructor
    · intro h
      refine ⟨a,live,firstBit,?_⟩
      have can : (b.1 ^^ b.2) = (u.2 ^^ v.2) := beq_iff_eq.mp h
      have atV : phi v.1 = (b.1 ^^ u.2) := ite_eq_left same.symm
      change (v.2 ^^ phi v.1) = b.2
      rw [atV]
      exact recover_second u.2 v.2 b.1 b.2 can
    · rintro ⟨w,readable,left,right⟩
      apply beq_iff_eq.mpr
      have got := coherent_voltage (e := p) readable first second same
      simpa only [edgeBit,left,right] using got
  · have formula : profileAt t p = some none := ite_eq_right same
    rw [formula]
    have atV : phi v.1 = (b.2 ^^ v.2) := by
      dsimp only [phi]
      rw [ite_eq_right (Ne.symm same),ite_eq_left rfl]
    have secondBit : a p.2 = b.2 :=
      (congrArg (fun x => v.2 ^^ x) atV).trans (recover_first v.2 b.2)
    exact ⟨fun _ => ⟨a,live,firstBit,secondBit⟩,fun _ => rfl⟩

theorem summarize_exact (q : Query) (b : Bits) :
    phaseOK (summarize q) b = true ↔ admits (Peel.code q.1,q.2) b := by
  obtain ⟨first,second⟩ := port_names q
  by_cases clean : (fastBad (padded q)).isEmpty = true
  · have out : summarize q = profileAt (table (imprint (padded q))) q.2 := ite_eq_left clean
    rw [out,profileAt_exact b first second]
    simp only [admits,table_exact,← clean_frame_models clean,code_pad]
  · have out : summarize q = none := ite_eq_right clean
    rw [out]
    have no : ¬ (Peel.code (padded q)).Satisfiable := fun yes => clean ((clean_iff_code _).mpr yes)
    constructor
    · intro h
      cases h
    · rintro ⟨a,model,_,_⟩
      exact (no ⟨a,(code_pad q a).mpr model⟩).elim

theorem summarize_sound {q : Query} {b : Bits} (yes : phaseOK (summarize q) b = true) :
    admits q b := by
  obtain ⟨a,model,left,right⟩ := (summarize_exact q b).mp yes
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,left,right⟩
  intro r used
  exact (Peel.row_code_models (Peel.Fixed.code_rows.mp model r used)).1

#print axioms clean_iff_code
#print axioms profileAt_exact
#print axioms summarize_exact
#print axioms summarize_sound

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort
