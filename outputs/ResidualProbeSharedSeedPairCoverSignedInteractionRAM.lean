import ResidualProbeSharedSeedPairCoverSignedInteractionNative
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformFlow

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.EdmondsKarp (encodeFlowInput ekWorkspace ekBound exists_edmondsKarp_program)
open Cslib.WordRAM (Basis Program Runs State step Fits)
open Turing.MultiTapeTM ComputableInPolyTime

private theorem range_as_fin (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem dense_layout (rows : List Term) :
    denseCapacities (arcs (names rows) rows) ((names rows).length+2) =
      Cslib.Algorithms.WordRAM.Karger.flattenMatrix (network rows).cap := by
  unfold denseCapacities
  rw [← range_as_fin]
  simp only [List.flatMap_map,List.map_map,Function.comp_def]
  change ((List.finRange _).flatMap fun x => (List.finRange _).map
    (fun y => (network rows).cap x y)) = _
  simp only [← List.ofFn_eq_map]
  rw [List.flatMap_ofFn_prod,Cslib.Algorithms.WordRAM.Karger.flattenMatrix]
  congr 1

theorem words_exact (rows : List Term) : words rows = encodeFlowInput (network rows) := by
  exact congrArg (fun ws => ((names rows).length+2)::0::1::ws) (dense_layout rows)

def capBound (rows : List Term) : Nat := ((arcs (names rows) rows).map Prod.snd).sum

theorem bound_every_capacity (rows : List Term) (u v : Fin ((names rows).length+2)) :
    (network rows).cap u v ≤ capBound rows := by
  unfold network capBound capacity
  exact (List.filter_sublist.map Prod.snd).sum_le_sum fun _ _ => Nat.zero_le _

def wordBudget (rows : List Term) : Nat :=
  let n := (names rows).length+2
  ekWorkspace n+ekBound n (capBound rows)

def width (rows : List Term) : Nat := (wordBudget rows).size

theorem width_fits (rows : List Term) :
    Fits (width rows) (ekWorkspace ((names rows).length+2)) ∧
      Fits (width rows) (ekBound ((names rows).length+2) (capBound rows)) := by
  have room := Nat.lt_size_self (wordBudget rows)
  exact ⟨(Nat.le_add_right ..).trans_lt room,(Nat.le_add_left ..).trans_lt room⟩

private abbrev N := encNat
private abbrev P := encPair N (encPair N (encPair N N))
private abbrev Ts := encList (encPair (encPair N N) P)

theorem word_budget_poly : ComputableInPolyTime wordBudget Ts N := by
  let n := unary_to_binary.comp (unary_add' ((length_list N).comp names_poly) (const 2))
  let sq := binary_mul' n n
  let as := arcs_poly.comp (names_poly.prod (id' (encIn := Ts)))
  let B := binary_sum.comp ((map (snd (encPair N N) N)).comp as)
  let workspace := binary_add' (const 4) (binary_add' (binary_mul' (const 2) sq) (binary_mul' (const 2) n))
  let bound := binary_add' (binary_add' (binary_add' (binary_mul' sq n) (binary_mul' sq B))
    (binary_mul' (const 3) B)) (const 1)
  exact (binary_add' workspace bound).of_enc_eq (fun rows => by simp [wordBudget,capBound,ekWorkspace,ekBound,Nat.add_assoc])

theorem width_poly_bounded : PolyBounded (fun rows : List Term => (Ts rows).length) width := by
  change PolyBounded (fun rows : List Term => (Ts rows).length) (fun rows => (wordBudget rows).size)
  simpa only [length_encNat_eq_size] using word_budget_poly.polyBounded_length

theorem machine_input_ram_exact :
    ∃ (R C pc : Nat), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ q p, prepare q = some p →
        machineInput q = some (words p.1,threshold p) ∧
        ∃ data steps result,
          Runs (width p.1) prog (State.init (words p.1)) ⟨pc,data⟩ steps ∧
          Cslib.WordRAM.step (width p.1) prog ⟨pc,data⟩ = .halt result ∧
          steps+1 ≤ C*((names p.1).length+3)^5 ∧
          (result ≤ threshold p ↔ within q.1 q.2) := by
  obtain ⟨R,C,pc,pos,prog,run⟩ := exists_edmondsKarp_program
  refine ⟨R,C,pc,pos,prog,?_⟩
  intro q p found
  have valid := prepare_sound found
  have fit := width_fits p.1
  obtain ⟨data,steps,result,_,runs,halt,cost,_,_,cut,_,_,value⟩ :=
    run (network p.1) (capBound p.1) (width p.1) (terminals_different p.1)
      (bound_every_capacity p.1) fit.1 fit.2
  have other := minimum_cut_spec p.1
  have agrees : result = minimumCutCost p.1 := by
    rw [value,minimumCutCost]
    exact Nat.le_antisymm (cut.2 _ other.1) (other.2 _ cut.1)
  refine ⟨by simp [machineInput,found],data,steps,result,?_,halt,cost,?_⟩
  · rwa [words_exact]
  · change result ≤ 2*p.2+cutOffset p.1 ↔ _
    rw [agrees,minimum_cut_threshold p.1 p.2 valid.1]
    exact valid.2.symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
