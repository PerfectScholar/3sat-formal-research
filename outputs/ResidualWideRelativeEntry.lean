import ResidualWideRelativeCompletionNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkNative
import ResidualJointParityPairPeelNative

/-! Assemble the wide completion for every observed component and feed it back to the mixed solver. -/
namespace CanonicalResidual.WideRelativeCompletion.Entry

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open SameScopeTrim (Names value)
open ScopeConsistency (Word)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch 

namespace Exterior
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
  (Report Batch Ready Model collect collect_spec collect_poly negative negative_poly)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
  (stamp)
end Exterior

namespace MixedSolver
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel
  (attempt attempt_exact attempt_poly)
end MixedSolver

set_option maxHeartbeats 1900000

def word (p : Clause Nat) : Word := p.map Prod.snd

def requestOf (r : Exterior.Report) : Request :=
  ((r.1,r.2.2.map word),(Exterior.negative r).map word)

def compileReport (r : Exterior.Report) : Option State := compile (requestOf r)

def merge (base : CNF Nat) (parts : List State) : State :=
  (parts.flatMap Prod.fst,base ++ parts.flatMap Prod.snd)

def assemble (batch : Exterior.Batch) : Option State :=
  let offered := batch.2.map compileReport
  if offered.all Option.isSome then some (merge batch.1 (offered.filterMap id)) else none

def attempt (rankCap phaseCap : Nat) (s : State) : Option Bool :=
  (Exterior.collect rankCap phaseCap s).bind fun batch =>
    (assemble batch).bind (MixedSolver.attempt rankCap)

def Holds (s : State) (a : Nat → Bool) : Prop := s.1.Holds a ∧ s.2.eval a = true

private theorem stamp_word (ns : Names) (a : Nat → Bool) :
    ∀ v ∈ ns,value ns (word (Exterior.stamp ns a)) v = a v := by
  intro v used
  have atIndex := List.getElem?_idxOf used
  simp [Exterior.stamp,word,List.map_map,value,List.getElem?_map,atIndex]

private theorem check_stamp {ns : Names} {s : State} (shape : Scoped ns s) (a : Nat → Bool) :
    check s ns (word (Exterior.stamp ns a)) = true ↔ Holds s a := by
  let b := value ns (word (Exterior.stamp ns a))
  have same : ∀ v ∈ ns,b v = a v := stamp_word ns a
  have frame : s.2.eval b = s.2.eval a := by
    apply CNF.eval_congr
    intro v seen
    obtain ⟨c,hc,k,l⟩ := CNF.mem_vars.mp seen
    exact same v ((shape.2 c hc).2 (v,k) l)
  have board : s.1.Holds b ↔ s.1.Holds a := by
    simp only [AffineSystem.Holds,AffineEquation.Holds]
    exact forall_congr' fun e => forall_congr' fun h => by
      rw [List.map_congr_left (fun v hv => same v (shape.1 e h hv))]
  exact (check_exact ..).trans (and_congr board (by rw [frame]))

theorem report_exact {base : CNF Nat} {r : Exterior.Report} {s : State} (binary : ProjectedPins.Binary base)
    (table : ∀ pins, pins ∈ r.2.1 ↔ pins ∈ ProjectedPins.projection base r.1)
    (found : compileReport r = some s) {a : Nat → Bool} (outside : base.eval a = true) :
    Holds s a ↔ Exterior.stamp r.1 a ∈ r.2.2 := by
  obtain ⟨_,shape,yes,no⟩ := compile_fits found
  have semantic : check s r.1 (word (Exterior.stamp r.1 a)) = true ↔ Holds s a := check_stamp shape a
  have feasible : Exterior.stamp r.1 a ∈ r.2.1 := (table _).mpr
    ((ProjectedPins.projection_exact binary _ _).mpr ⟨a,outside,rfl⟩)
  by_cases present : Exterior.stamp r.1 a ∈ r.2.2
  · have local_ : word (Exterior.stamp r.1 a) ∈ (requestOf r).1.2 :=
      List.mem_map_of_mem present
    simp only [present,iff_true]
    exact semantic.mp (yes _ local_)
  · have local_ : word (Exterior.stamp r.1 a) ∈ (requestOf r).2 :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨feasible,by simpa using present⟩)
    have rejected : check s r.1 (word (Exterior.stamp r.1 a)) = false := no _ local_
    rw [← semantic,rejected]
    simp [present]

theorem report_domain {base : CNF Nat} {r : Exterior.Report} (binary : ProjectedPins.Binary base)
    (table : ∀ pins, pins ∈ r.2.1 ↔ pins ∈ ProjectedPins.projection base r.1)
    (included : r.2.2 ⊆ r.2.1) : (compileReport r).isSome = true ↔
      ∃ s,Scoped r.1 s ∧ ∀ a,base.eval a = true → (Holds s a ↔ Exterior.stamp r.1 a ∈ r.2.2) := by
  constructor
  · intro ready
    obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp ready
    exact ⟨s,(compile_fits found).2.1,fun a good => report_exact binary table found good⟩
  · rintro ⟨s,shape,fully⟩
    apply (compile_domain (requestOf r)).mpr
    refine ⟨s,shape,?_,?_⟩
    · intro w used
      obtain ⟨row,seen,rfl⟩ := List.mem_map.mp used
      obtain ⟨a,baseModel,rfl⟩ := (ProjectedPins.projection_exact binary _ _).mp
        ((table _).mp (included seen))
      exact (check_stamp shape a).mpr ((fully a baseModel).mpr seen)
    · intro w used
      obtain ⟨row,seen,rfl⟩ := List.mem_map.mp used
      obtain ⟨feasible,negative⟩ := List.mem_filter.mp seen
      obtain ⟨a,baseModel,rfl⟩ := (ProjectedPins.projection_exact binary _ _).mp ((table _).mp feasible)
      apply Bool.eq_false_iff.mpr
      intro hit
      have yes := (fully a baseModel).mp ((check_stamp shape a).mp hit)
      simp at negative
      exact negative yes

theorem assemble_domain (batch : Exterior.Batch) (ready : Exterior.Ready batch) :
    (assemble batch).isSome = true ↔
      ∀ r ∈ batch.2,∃ s,Scoped r.1 s ∧ ∀ a,batch.1.eval a = true →
        (Holds s a ↔ Exterior.stamp r.1 a ∈ r.2.2) := by
  have condition : ((batch.2.map compileReport).all Option.isSome = true) ↔
      ∀ r ∈ batch.2,∃ s,Scoped r.1 s ∧ ∀ a,batch.1.eval a = true →
        (Holds s a ↔ Exterior.stamp r.1 a ∈ r.2.2) := by
    simp only [List.all_eq_true,List.forall_mem_map]
    exact forall_congr' fun r => forall_congr' fun used =>
      report_domain ready.1 (ready.2 r used).1 (ready.2 r used).2
  rw [← condition]
  by_cases yes : (batch.2.map compileReport).all Option.isSome = true <;>
    simp only [assemble,yes,ite_true,ite_false,Option.isSome_some,Option.isSome_none,Bool.false_eq_true]


private theorem merge_exact (base : CNF Nat) (parts : List State) (a : Nat → Bool) :
    Holds (merge base parts) a ↔ base.eval a = true ∧ ∀ s ∈ parts,Holds s a := by
  simp only [merge,Holds,AffineSystem.Holds,List.forall_mem_flatMap,CNF.eval_append,Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff]
  constructor
  · rintro ⟨aff,base,left⟩
    exact ⟨base,fun s hs => ⟨aff s hs,left s hs⟩⟩
  · rintro ⟨base,all⟩
    exact ⟨fun s hs => (all s hs).1,base,fun s hs => (all s hs).2⟩

private theorem assemble_data {batch : Exterior.Batch} {s : State} (found : assemble batch = some s) :
    (batch.2.map compileReport).all Option.isSome = true ∧
      s = merge batch.1 ((batch.2.map compileReport).filterMap id) := by
  dsimp only [assemble] at found
  split at found
  · exact ⟨by assumption,(Option.some.inj found).symm⟩
  · contradiction

theorem assemble_exact {batch : Exterior.Batch} {s : State}
    (ready : Exterior.Ready batch) (found : assemble batch = some s) (a : Nat → Bool) :
    Holds s a ↔ Exterior.Model batch a := by
  obtain ⟨yes,rfl⟩ := assemble_data found
  rw [merge_exact]
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro exterior_ok
  constructor
  · intro all r used
    have got : compileReport r ∈ batch.2.map compileReport := List.mem_map_of_mem used
    obtain ⟨q,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp yes _ got)
    have attached : q ∈ (batch.2.map compileReport).filterMap id :=
      List.mem_filterMap.mpr ⟨compileReport r,got,wrote⟩
    exact (report_exact ready.1 (ready.2 r used).1 wrote exterior_ok).mp (all _ attached)
  · intro all part used
    obtain ⟨row,found,wrote⟩ := List.mem_filterMap.mp used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp found
    exact (report_exact ready.1 (ready.2 r hr).1 wrote exterior_ok).mpr (all r hr)

theorem attempt_exact {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (found : attempt rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,observed,after⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨out,compiled,reply⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨ready,same⟩ := Exterior.collect_spec observed
  exact (MixedSolver.attempt_exact reply).trans
    ((exists_congr (assemble_exact ready compiled)).trans same)

end CanonicalResidual.WideRelativeCompletion.Entry

