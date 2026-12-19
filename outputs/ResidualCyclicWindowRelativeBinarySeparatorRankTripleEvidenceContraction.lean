import ResidualCyclicWindowRelativeBinarySeparatorRankTripleEvidence
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleLift

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleEvidence

open Cslib.Logic.PL
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (Names outsideRows mem_outside)
open TernaryMixedRelation (Point Table pointOf)
open TripleBatch (Group Ports Request Assembly erased)
open TripleLift (Prepared assembly chooseNames chooseNames_data offPorts)
open TripleLift.Compiler (Naming compile compile_shape compile_forward compile_lift)
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (localState)
open BinaryTorsoPath.Mixed (orElse_sound)

set_option maxRecDepth 16000
set_option maxHeartbeats 3700000

def assemble (p : Ports) (gs : List Group) (t : Table) : Option Prepared :=
  let chosen := TripleSubbatch.compatible gs t
  (chooseNames p (erased chosen).dedup).map fun w => (chosen,compile w t)

def prepare (cap : Nat) (q : Request) : Option Prepared :=
  let gs := TripleBatch.reports cap q
  assemble q.2 gs (live gs)

theorem assemble_data {p : Ports} {gs : List Group} {out : Prepared}
    (hit : assemble p gs (live gs) = some out) :
    out.1 = selected gs ∧ ∃ w,chooseNames p (erased out.1).dedup = some w ∧ out.2 = compile w (live gs) := by
  obtain ⟨w,picked,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨rfl,w,picked,rfl⟩

theorem model_live {q : Request} {gs : List Group} (valid : TripleBatch.Valid q gs)
    {a : Nat → Bool} (holds : Model q.1 a) : (live gs).contains (pointOf q.2 a) = true := by
  have allowed := ((TripleBatch.local_projection valid a).mpr ⟨a,holds,fun _ _ => rfl⟩).2.1
  refine (live_iff gs _).mpr fun g hg => ?_
  apply Bool.eq_false_iff.mpr
  exact fun no => (valid g hg).2.2 _ no (allowed g hg)

theorem reports_coherent {q : Request} {gs : List Group} (valid : TripleBatch.Valid q gs) : Coherent gs := by
  intro g hg p yes
  apply Bool.eq_false_iff.mpr
  exact fun no => (valid g hg).2.2 _ no ((valid g hg).2.1 _ yes)

theorem replace_projected {q : Request} {gs : List Group} {out : Prepared}
    (valid : TripleBatch.Valid q gs) (hit : assemble q.2 gs (live gs) = some out) (a : Nat → Bool) :
    (∃ b,Model (TripleBatch.replace q.1 (assembly out)) b ∧ ∀ i ∉ erased out.1,b i = a i) ↔
      (∃ b,Model q.1 b ∧ ∀ i ∉ erased out.1,b i = a i) := by
  obtain ⟨same,w,picked,summary⟩ := assemble_data hit
  have validSelected : TripleBatch.Valid q out.1 := by
    rw [same]
    exact fun g used => valid g ((selected_sublist gs).subset used)
  obtain ⟨ports,_,left,right,apart⟩ := chooseNames_data (List.nodup_dedup _) picked
  have first := List.mem_dedup.mp left
  have second := List.mem_dedup.mp right
  have off₁ : w.2.1 ∉ AffineScopedShortening.labels w.1 := by
    rw [ports]; exact offPorts validSelected first
  have off₂ : w.2.2 ∉ AffineScopedShortening.labels w.1 := by
    rw [ports]; exact offPorts validSelected second
  have output : out.2.2 = (compile w (live gs)).2 := congrArg Prod.snd summary
  constructor
  · rintro ⟨b,holds,agrees⟩
    simp only [assembly,TripleBatch.replace,Model,AffineRelativeBasis.holds_append,CNF.eval_append,
      Bool.and_eq_true,output] at holds
    obtain ⟨⟨aff,extra⟩,ordinary,outside⟩ := holds
    have alive := compile_forward w _ b ⟨extra,ordinary⟩
    rw [ports] at alive
    have localModels (g : Group) (used : g ∈ out.1) : TripleBatch.Admits (localState q.1 g.1,q.2) (pointOf q.2 b) := by
      obtain ⟨_,accepts⟩ := selected_iff.mp (same ▸ used)
      exact (validSelected g used).2.1 _ (accepts _ alive)
    obtain ⟨c,model,corresponds⟩ :=
      (TripleBatch.local_projection validSelected b).mp ⟨aff,localModels,outside⟩
    exact ⟨c,model,fun i hi => (corresponds i hi).trans (agrees i hi)⟩
  · rintro ⟨c,model,agrees⟩
    have alive : (live gs).contains (pointOf w.1 c) = true := by
      rw [ports]; exact model_live valid model
    obtain ⟨b,summaryModel,unchanged⟩ := compile_lift w _ c apart off₁ off₂ alive
    have outside (i : Nat) (hi : i ∉ erased out.1) : b i = c i :=
      unchanged i (fun eq => hi (eq ▸ first)) (fun eq => hi (eq ▸ second))
    obtain ⟨aff,_,body⟩ := (TripleBatch.local_projection validSelected b).mpr
      ⟨c,model,fun i hi => (outside i hi).symm⟩
    refine ⟨b,?_,fun i hi => (outside i hi).trans (agrees i hi)⟩
    simp only [assembly,TripleBatch.replace,Model,AffineRelativeBasis.holds_append,CNF.eval_append,
      Bool.and_eq_true,output]
    exact ⟨⟨aff,summaryModel.1⟩,summaryModel.2,body⟩

theorem assemble_budget {p : Ports} {gs : List Group} {out : Prepared}
    (hit : assemble p gs (live gs) = some out) :
    out.2.1 ≤ 2 ∧ out.2.1 < (erased out.1).dedup.length ∧ Small out.2.2.2 := by
  obtain ⟨_,w,picked,summary⟩ := assemble_data hit
  obtain ⟨_,large,_,_,_⟩ := chooseNames_data (List.nodup_dedup _) picked
  rw [summary]
  have ⟨bound,width⟩ := compile_shape w (live gs)
  exact ⟨bound,by omega,width⟩

theorem replace_sat {q : Request} {gs : List Group} {out : Prepared}
    (valid : TripleBatch.Valid q gs) (hit : assemble q.2 gs (live gs) = some out) :
    Satisfiable (TripleBatch.replace q.1 (assembly out)) ↔ Satisfiable q.1 := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,holds,_⟩ := (replace_projected valid hit a).mp ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,holds⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,holds,_⟩ := (replace_projected valid hit a).mpr ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,holds⟩

def decideWith (cap : Nat) (q : Request) (gs : List Group) (t : Table) : Option Bool :=
  if t.isEmpty then some false else
    (assemble q.2 gs t).bind fun out => JointSaturation.solveFixed cap (TripleBatch.replace q.1 (assembly out))

def tryEvidence (cap : Nat) (q : Request) (gs : List Group) : Option Bool :=
  decideWith cap q gs (live gs)

theorem tryEvidence_exact {cap : Nat} {q : Request} {gs : List Group} {b : Bool}
    (valid : TripleBatch.Valid q gs) (small : Small q.1.2) (out : tryEvidence cap q gs = some b) :
    b = true ↔ Satisfiable q.1 := by
  unfold tryEvidence decideWith at out
  split at out
  · rename_i empty
    have answer : false = b := Option.some.inj out
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,h⟩
    have alive := model_live valid h
    rw [List.isEmpty_iff.mp empty] at alive
    contradiction
  · obtain ⟨p,found,reply⟩ := Option.bind_eq_some_iff.mp out
    have width : Small (TripleBatch.replace q.1 (assembly p)).2 := by
      intro r hr
      rcases List.mem_append.mp hr with add | keep
      · exact (assemble_budget found).2.2 r add
      · exact small r (mem_outside.mp keep).1
    exact (JointSaturation.solveFixed_exact width reply).trans (replace_sat valid found)

def tryPorts (cap : Nat) (q : Request) : Option Bool :=
  tryEvidence cap q (TripleBatch.reports cap q)

def tryPortsShared (cap : Nat) (q : Request) : Option Bool :=
  let gs := TripleBatch.reports cap q
  (tryEvidence cap q gs).orElse (fun _ => TripleLift.tryFromReports cap q gs)

theorem tryPortsShared_exact {cap : Nat} {q : Request} {b : Bool} (small : Small q.1.2)
    (out : tryPortsShared cap q = some b) : b = true ↔ Satisfiable q.1 := by
  change (tryPorts cap q).orElse (fun _ => TripleLift.tryPortsShared cap q) = some b at out
  exact orElse_sound (fun _ => tryEvidence_exact (TripleBatch.reports_valid cap q) small)
    (fun _ => TripleLift.tryPortsShared_exact small) out

theorem tryPortsShared_retains {cap : Nat} {q : Request} {b : Bool} (small : Small q.1.2)
    (old : TripleLift.tryPortsShared cap q = some b) : tryPortsShared cap q = some b := by
  change (tryPorts cap q).orElse (fun _ => TripleLift.tryPortsShared cap q) = some b
  cases h : tryPorts cap q with
  | none => exact old
  | some a =>
    have newMeaning := tryEvidence_exact (TripleBatch.reports_valid cap q) small h
    have same : a = b := Bool.eq_iff_iff.mpr (newMeaning.trans (TripleLift.tryPortsShared_exact small old).symm)
    exact congrArg some same

def tryTriplesShared (cap : Nat) (s : State) : Option Bool :=
  (TripleBatch.Geometry.candidates (candidates s)).findSome? fun p => tryPortsShared cap (s,p)

theorem tryTriplesShared_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : tryTriplesShared cap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some out
  exact tryPortsShared_exact (q := (s,p)) small hit

theorem tryTriplesShared_retains {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (old : TripleLift.tryTriplesShared cap s = some b) : tryTriplesShared cap s = some b := by
  cases out : tryTriplesShared cap s with
  | none =>
    obtain ⟨p,used,prior⟩ := List.exists_of_findSome?_eq_some old
    have answer := tryPortsShared_retains (q := (s,p)) small prior
    have absent := List.findSome?_eq_none_iff.mp out p used
    rw [answer] at absent
    contradiction
  | some a =>
    have same := Bool.eq_iff_iff.mpr ((tryTriplesShared_exact small out).trans
      (TripleLift.tryTriplesShared_exact small old).symm)
    exact congrArg some same

#print axioms model_live
#print axioms replace_projected
#print axioms assemble_budget
#print axioms tryEvidence_exact
#print axioms tryTriplesShared_exact
#print axioms tryTriplesShared_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleEvidence
