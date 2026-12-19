import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCostTableScale
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2700000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev A := encPair N N
private abbrev Ls := encCutChoices
private abbrev H := encHubInput
private abbrev Ns := encList N
private abbrev O := encOption N
private abbrev T := encCostTable

private theorem nat_list_gcd_poly :
    ComputableInPolyTime (fun ds : List Nat => ds.foldr Nat.gcd 0) Ns N := by
  let P := encPair B N
  have step : ComputableInPolyTime (fun p : (Bool × Nat) × Nat => Nat.gcd p.2 p.1.2) (encPair P N) N :=
    binary_gcd' (snd P N) (fst P N).snd'
  have run := foldlWith_of_bounded_growth (step := fun (_ : Bool) state value => Nat.gcd value state)
    (const (encIn := Ns) (encOut := B) false) (listReverse N) (const 0) step
    (growth := fun ds => (Ns ds).length) .self (fun ds state value seen => by
      by_cases z : value = 0
      · simp [z]
      · have hit : (N value).length ∈ ds.map (fun x => (N x).length) :=
          List.mem_map_of_mem (List.mem_reverse.mp seen)
        have len := (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hit).trans
          (sum_length_le_length_encList N ds)
        have size : (N (value.gcd state)).length ≤ (N value).length :=
          length_encNat_mono (Nat.gcd_le_left state (Nat.pos_of_ne_zero z))
        exact (size.trans len).trans (Nat.le_add_left _ _))
  exact run.of_enc_eq (fun ds => by rw [List.foldr_eq_foldl_reverse])

theorem demand_scale_poly : ComputableInPolyTime demandScale Ls N :=
  binary_max' (const 1) (nat_list_gcd_poly.comp (map (fst N A)))

private theorem divide_demands_poly :
    ComputableInPolyTime (fun p : Nat × List CutChoice => p.2.map (divideDemand p.1)) (encPair N Ls) Ls := by
  let P := encPair N Ls
  let input := fst P encCutChoice
  let row := snd P encCutChoice
  exact mapWithInput (f := fun (p : Nat × List CutChoice) x => divideDemand p.1 x)
    (snd N Ls) ((binary_div' row.fst' input.fst').prod row.snd')

private theorem demand_limit_binary_poly : ComputableInPolyTime demandLimit Ls N :=
  binary_sum.comp (map (fst N A))

private theorem scaled_hub_demand_poly : ComputableInPolyTime scaledHubDemand H N := by
  let raw := snd A Ls
  exact demand_limit_binary_poly.comp (divide_demands_poly.comp ((demand_scale_poly.comp raw).prod raw))

private theorem has_scaled_split_poly :
    ComputableInPolyTime (fun p : (Nat × (Nat × Nat)) × CostTable => hasScaledSplit p.1.1 p.1.2.1 p.1.2.2 p.2)
      encSplitCheck B := by
  let E := encSplitCheck
  let row := encPair O U
  let S := encPair E row
  let outer := fst S N
  let data := outer.fst'.fst'
  let index := unary_to_binary.comp outer.snd'.snd'
  let mass := binary_add' data.snd'.fst' (binary_mul' index data.snd'.snd')
  let small := binary_min' mass (binary_sub' data.fst' mass)
  let test := binary_lt' (snd S N) small
  let verdict := optionElimWithInput
    (body := fun (p : ((Nat × (Nat × Nat)) × CostTable) × (Option Nat × Nat)) c =>
       decide (c < min (p.1.1.2.1+p.2.2*p.1.1.2.2) (p.1.1.1-(p.1.1.2.1+p.2.2*p.1.1.2.2))))
    (snd E row).fst' (const false) test
  exact anyWithInput
    (test := fun (p : (Nat × (Nat × Nat)) × CostTable) (r : Option Nat × Nat) =>
      r.1.elim false (fun c => decide (c < min (p.1.2.1+r.2*p.1.2.2) (p.1.1-(p.1.2.1+r.2*p.1.2.2)))))
    ((zipIdx O).comp (snd (encPair N (encPair N N)) T)) verdict

private theorem scaled_hub_phase_poly (right : Bool) :
    ComputableInPolyTime (fun p : Nat × HubInput => scaledHubPhase right p.1 p.2) (encPair U H) B := by
  let q := snd U H
  let g := demand_scale_poly.comp ((snd A Ls).comp q)
  let rows := divide_demands_poly.comp (g.prod ((hub_choices_poly right).comp q))
  let cap := fst U H
  let scaled := scaled_hub_demand_poly.comp q
  let clipped := binary_to_unary_bounded (binary_min' scaled (unary_to_binary.comp cap)) cap
    (fun p => Nat.min_le_right _ p.1)
  let table := build_costs_poly.comp (clipped.prod rows)
  let margin := (hub_total_poly.comp q).prod (((hub_offset_poly right).comp q).prod g)
  exact has_scaled_split_poly.comp (margin.prod table)

theorem try_scaled_hub_poly :
    ComputableInPolyTime (fun p : Nat × HubInput => tryScaledHub p.1 p.2) (encPair U H) (encOption B) := by
  let guard := binary_le' (scaled_hub_demand_poly.comp (snd U H)) (unary_to_binary.comp (fst U H))
  let run := (optionSome B).comp (bool_or' (scaled_hub_phase_poly false) (scaled_hub_phase_poly true))
  exact (guard.ite run (const none)).of_enc_eq (fun p => by simp [tryScaledHub])

theorem try_linear_scaled_hub_poly (perLeaf : Nat) :
    ComputableInPolyTime (tryLinearScaledHub perLeaf) H (encOption B) := by
  let count := (length_list encCutChoice).comp (snd A Ls)
  exact try_scaled_hub_poly.comp ((unary_mul' count (const perLeaf)).prod (id' (encIn := H)))

theorem try_linear_scaled_hub_uniform_total (q : HubInput) (w : Nat) (positive : 0 < w)
    (equal : ∀ p ∈ q.2, p.1 = w) :
    tryLinearScaledHub 1 q = some (weightedHubViolation q) := by
  have room : scaledHubDemand q ≤ q.2.length*1 := by simp [scaled_hub_uniform_demand q w positive equal]
  rw [tryLinearScaledHub,tryScaledHub,ite_eq_left room,scaled_hub_phase_exact room,scaled_hub_phase_exact room,
    weightedHubViolation]

#print axioms demand_scale_poly
#print axioms try_scaled_hub_poly
#print axioms try_linear_scaled_hub_poly
#print axioms try_linear_scaled_hub_uniform_total

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
