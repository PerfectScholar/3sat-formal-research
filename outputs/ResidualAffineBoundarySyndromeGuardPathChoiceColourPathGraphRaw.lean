import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathGraphNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

theorem signals_length (t : Track) : (signals t).length = 2*t.length := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    simp only [signals,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
    unfold signals at ih
    omega

theorem track_edge_count (r : Nat) (t : Track) : (trackEdges r t).length = 4*t.length+5 := by
  simp only [trackEdges,line,spokes,terminals,List.length_append,List.length_map,List.length_zipIdx,
    List.length_range,List.length_cons,List.length_nil,signals_length]
  omega

theorem edge_count (bs : Bank) :
    (edges bs).length = 3+3*(railNames bs).length+4*(bs.map List.length).sum+5*bs.length := by
  have railCount (names : List Nat) : (names.flatMap rails).length = 3*names.length := by
    induction names with
    | nil => rfl
    | cons x names ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 3 + 3*names.length = 3*(names.length+1)
      omega
  have chainCount (rows : List (Track × Nat)) :
      (rows.flatMap (fun p => trackEdges p.2 p.1)).length =
        4*(rows.map (fun p => p.1.length)).sum+5*rows.length := by
    induction rows with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons,List.length_append,track_edge_count,List.map_cons,List.sum_cons,
        List.length_cons,ih]
      omega
  have desc : bs.zipIdx.map (fun p => p.1.length) = bs.map List.length := by
    rw [show (fun p : Track × Nat => p.1.length) = List.length ∘ Prod.fst from rfl,← List.map_map,
      List.zipIdx_map_fst]
  simp only [edges,List.length_append,railCount,chainCount,desc,List.length_zipIdx,triangle,
    List.length_cons,List.length_nil]
  omega

/-- The promised bank is checked against the full encoded input before use. -/
def checked (p : CNF Nat × Bank) : Option Bool :=
  if p.1 == rawBank p.2 then Symbolic.attempt ([],p.2) else none

theorem checked_exact {p : CNF Nat × Bank} {b : Bool} (hit : checked p = some b) :
    b = true ↔ p.1.Satisfiable := by
  unfold checked at hit
  split at hit
  · rename_i ok
    rw [beq_iff_eq.mp ok,raw_exact]
    exact Symbolic.attempt_exact hit
  · simp at hit

theorem checked_self (bs : Bank) : checked (rawBank bs,bs) = Symbolic.attempt ([],bs) := by
  simp [checked]

theorem checked_poly :
    ComputableInPolyTime checked (encPair encCNF encBank) (encOption encBool) := by
  let f := fst encCNF encBank
  let bank := snd encCNF encBank
  let verify := beq f (rawBank_poly.comp bank)
  let project := (const (encOut := encSystem) []).prod bank
  exact verify.ite (Symbolic.attempt_poly.comp project) (const none)

theorem paired_raw_verdicts :
    checked (rawBank (cascade true).2,(cascade true).2) = some true ∧
      checked (rawBank (cascade false).2,(cascade false).2) = some false := by
  rw [checked_self,checked_self]
  exact cascade_verdicts

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization
