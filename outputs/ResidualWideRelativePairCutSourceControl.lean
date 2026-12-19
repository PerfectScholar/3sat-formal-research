import ResidualWideRelativePairCutNative
import ResidualWideRelativeComponentsSourceControl

namespace CanonicalResidual.WideRelativeCompletion.PairCut.SourceControl

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open SameScopeTrim (Names)
open Entry.Exterior (Batch Report collect)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

def forecast (s : State) : CNF Nat :=
  let out := LocalRank.layout s
  out.2 ++ out.1.map (fun ns => Components.shape (boundary out.2.distinctVars ns))

set_option maxHeartbeats 1700000

private theorem report_ports {xs : List Names} {probe : Names → Option Report} {port : Names → Names}
    (wrote : ∀ x r, probe x = some r → r.1 = port x) (live : (xs.map probe).all Option.isSome = true) :
    (((xs.map probe).filterMap id).map Prod.fst) = xs.map port := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have response : (probe x).isSome = true ∧ (xs.map probe).all Option.isSome = true := by
      simpa only [List.map_cons,List.all_cons,Bool.and_eq_true] using live
    obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp response.1
    simp only [List.map_cons,List.filterMap_cons,found,id_eq]
    change r.1 :: (((xs.map probe).filterMap id).map Prod.fst) = port x :: xs.map port
    rw [wrote _ _ found,ih response.2]

theorem collected_scaffold {s : State} {k cap : Nat} {batch : Batch}
    (live : XORSAT.solve s.1 = true) (hit : collect k cap s = some batch) :
    Components.scaffold batch = forecast s := by
  let out := LocalRank.layout s
  have completed : LocalRank.Tables.finish out.2 (LocalRank.Tables.gather k cap s out) = some batch := by
    by_cases thin : s.2.all AffineBinaryAbsorption.binary = true
    · simpa only [LocalRank.Tables.collect,thin,live,ite_true] using hit
    · simp [LocalRank.Tables.collect,thin] at hit
  unfold LocalRank.Tables.finish at completed
  split at completed
  · rename_i all
    obtain rfl := Option.some.inj completed
    let probe := LocalRank.Tables.observeSite k cap s out.2 out.2.distinctVars
    have ports : (((out.1.map probe).filterMap id).map Prod.fst) =
        out.1.map (boundary out.2.distinctVars) :=
      report_ports (fun _ _ wrote => (LocalRank.Tables.observe_data wrote).1) all
    change out.2 ++ (((out.1.map probe).filterMap id).map (fun r => Components.shape r.1)) = forecast s
    calc
      _ = out.2 ++ ((((out.1.map probe).filterMap id).map Prod.fst).map Components.shape) := by
        rw [List.map_map]
        rfl
      _ = forecast s := by rw [ports,List.map_map]; rfl
  · contradiction

def raw : State :=
  let s := Components.SourceControl.raw
  (s.1,s.2 ++ [[(0,true),(10,true)],[(1,true),(11,true)]])

theorem raw_collects : ∃ batch, collect 2 16 raw = some batch := by
  have thin : ProjectedPins.Binary raw.2 := by
    have h : raw.2.all (fun c => Decidable.decide (c.length ≤ 2)) = true := by decide +kernel
    exact fun _ used => of_decide_eq_true (List.all_eq_true.mp h _ used)
  apply LocalRank.Tables.collect_complete (w := 3) thin (by decide)
  · have h : (LocalRank.layout raw).1.all (fun b => Decidable.decide ((LocalRank.piece raw b).1.length ≤ 2)) = true := by
      decide +kernel
    exact fun _ used => of_decide_eq_true (List.all_eq_true.mp h _ used)
  · have h : (LocalRank.layout raw).1.all (fun b =>
          Decidable.decide ((boundary (LocalRank.layout raw).2.distinctVars b).length ≤ 3)) = true := by
      decide +kernel
    exact fun _ used => of_decide_eq_true (List.all_eq_true.mp h _ used)

private def rawWitness (v : Nat) : Bool := [4,6,14,16].contains v

private theorem raw_live : XORSAT.solve raw.1 = true := by
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨rawWitness,?_⟩
  intro e used
  change e ∈ [⟨[0,4,5],true⟩,⟨[1,2,4,5,6],false⟩,⟨[10,14,15],true⟩,⟨[11,12,14,15,16],false⟩] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> decide +kernel

theorem raw_cut_collected : ∃ batch, collect 2 16 raw = some batch ∧
    ∃ q ∈ catalogue batch, q.1 = (0,1) := by
  obtain ⟨batch,seen⟩ := raw_collects
  refine ⟨batch,seen,?_⟩
  have located : (catalogueFor (forecast raw)).any (fun q => q.1 == (0,1)) = true := by
    decide +kernel
  obtain ⟨q,used,eq⟩ := List.any_eq_true.mp located
  exact ⟨q,by rwa [catalogue,collected_scaffold raw_live seen],beq_iff_eq.mp eq⟩

end CanonicalResidual.WideRelativeCompletion.PairCut.SourceControl
