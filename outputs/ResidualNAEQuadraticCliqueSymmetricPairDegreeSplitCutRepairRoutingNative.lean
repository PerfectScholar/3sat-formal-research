import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairRouting
import ResidualNAEQuadraticTwoSumMatchSidesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev Ns := encList N
private abbrev D := encDemand
private abbrev W := encWire
private abbrev Ds := encDemands
private abbrev Ws := encWires
private abbrev G := encNetwork
private abbrev Gs := encList G
private abbrev Q := encPair G N
private abbrev T := encPair N (encPair Ns Ks)
private abbrev P := encPair T G
private abbrev L := encPair P N

private theorem dedup_names_poly : ComputableInPolyTime List.eraseDups Ns Ns :=
  ClassCounts.TwoSum.Match.dedup_poly N (beq (fst N N) (snd N N))

private theorem away_names_poly : ComputableInPolyTime (fun p : Network × Nat => awayNames p.1 p.2) Q Ns := by
  let v := snd Q N
  let root := (fst Q N).snd'
  let different := bool_not.comp (beq v root)
  exact filterWithInput (test := fun (p : Network × Nat) v => v != p.2)
    (network_names_poly.comp (fst G N)) different

private theorem away_wires_poly : ComputableInPolyTime (fun p : Network × Nat => awayWires p.1 p.2) Q Ks := by
  let key := (snd Q W).fst'
  let root := (fst Q W).snd'
  let offLeft := bool_not.comp (beq key.fst' root)
  let offRight := bool_not.comp (beq key.snd' root)
  let keep := filterWithInput
    (test := fun (p : Network × Nat) (w : Key × Nat) => (w.1.1 != p.2) && (w.1.2 != p.2))
    (fst G N).snd' (bool_and' offLeft offRight)
  exact (map (fst K N)).comp keep

private theorem port_route_poly : ComputableInPolyTime (fun p : Network × Nat => portRoute p.1 p.2) Q T :=
  (snd G N).prod (away_names_poly.prod away_wires_poly)

private theorem vertex_part_poly : ComputableInPolyTime (fun p : PortRoute × Nat => vertexPart p.1 p.2)
    (encPair T N) N := by
  let root := (fst T N).fst'
  let name := snd T N
  let rep := rep_poly.comp ((fst T N).snd'.prod name)
  exact (beq name root).ite root rep

private theorem wire_part_poly :
    ComputableInPolyTime (fun p : PortRoute × (Key × Nat) => wirePart p.1 p.2) (encPair T W) N := by
  let t := fst T W
  let key := (snd T W).fst'
  let anchor := (beq key.fst' t.fst').ite key.snd' key.fst'
  exact vertex_part_poly.comp (t.prod anchor)

private theorem part_labels_poly :
    ComputableInPolyTime (fun p : PortRoute × Network => partLabels p.1 p.2) P Ns := by
  let labels := mapWithInput (f := fun (p : PortRoute × Network) v => vertexPart p.1 v)
    (network_names_poly.comp (snd T G)) (vertex_part_poly.comp ((fst P N).fst'.prod (snd P N)))
  exact dedup_names_poly.comp labels

private theorem part_at_poly : ComputableInPolyTime (fun p : (PortRoute × Network) × Nat =>
    partAt p.1.1 p.1.2 p.2) L G := by
  let d := snd L D
  let td := fst L D
  let wd := vertex_part_poly.comp (td.fst'.fst'.prod d.fst')
  let w := snd L W
  let tw := fst L W
  let ww := wire_part_poly.comp (tw.fst'.fst'.prod w)
  let charges := filterWithInput (test := fun (p : (PortRoute × Network) × Nat) (d : Nat × Nat) => vertexPart p.1.1 d.1 == p.2)
    (fst P N).snd'.fst' (beq wd td.snd')
  let wires := filterWithInput (test := fun (p : (PortRoute × Network) × Nat) (w : Key × Nat) => wirePart p.1.1 w == p.2)
    (fst P N).snd'.snd' (beq ww tw.snd')
  exact charges.prod wires

theorem parts_at_poly : ComputableInPolyTime (fun p : Network × Nat => partsAt p.1 p.2) Q Gs := by
  let stage := port_route_poly.prod (fst G N)
  let decode := mapWithInput (f := fun (p : PortRoute × Network) k => partAt p.1 p.2 k)
    part_labels_poly part_at_poly
  exact decode.comp stage

private theorem total_demand_poly : ComputableInPolyTime totalDemand G N := by
  let loads := (map (snd N N)).comp (fst Ds Ws)
  exact (binary_sum.comp loads).of_enc_eq (fun q => congrArg N (by simp [totalDemand,mass]))

private theorem join_parts_poly : ComputableInPolyTime joinParts Gs G :=
  (flatMapWithInput (f := fun (_ : List Network) q => q.1) id' (snd Gs G).fst').prod
    (flatMapWithInput (f := fun (_ : List Network) q => q.2) id' (snd Gs G).snd')

private theorem prepare_parts_poly :
    ComputableInPolyTime (fun p : Nat × List Network => prepareParts p.1 p.2) (encPair N Gs) Gs := by
  let T := encPair N Gs
  let ctx := fst T G
  let part := snd T G
  let available := (total_demand_poly.comp join_parts_poly).comp ctx.snd'
  let outside := binary_sub' available (total_demand_poly.comp part)
  let demands := cons' (ctx.fst'.prod outside) part.fst'
  exact mapWithInput (f := fun (p : Nat × List Network) q =>
    reserveDemand p.1 (totalDemand (joinParts p.2)) q) (snd N Gs) (demands.prod part.snd')

theorem prepared_at_poly : ComputableInPolyTime (fun p : Network × Nat => preparedAt p.1 p.2) Q Gs :=
  prepare_parts_poly.comp ((snd G N).prod parts_at_poly)

def outsideParts (q : Network) (root : Nat) : List Nat :=
  ((awayNames q root).map (vertexPart (portRoute q root))).eraseDups

def separatesAt (q : Network) (root : Nat) : Bool := decide (2 ≤ (outsideParts q root).length)

def findOnePort (q : Network) : Option Nat := (names q).find? (separatesAt q)

def prepareOnePort (q : Network) : Option (Nat × List Network) :=
  (findOnePort q).map fun root => (root,preparedAt q root)

private theorem outside_parts_poly : ComputableInPolyTime (fun p : Network × Nat => outsideParts p.1 p.2) Q Ns := by
  let t := port_route_poly.comp (fst Q N)
  let label := vertex_part_poly.comp (t.prod (snd Q N))
  exact dedup_names_poly.comp
    (mapWithInput (f := fun (p : Network × Nat) v => vertexPart (portRoute p.1 p.2) v)
      away_names_poly label)

theorem find_one_port_poly : ComputableInPolyTime findOnePort G (encOption N) := by
  let count := (length_list N).comp outside_parts_poly
  exact findWithInput (test := separatesAt) network_names_poly (unary_le' (const 2) count)

theorem prepare_one_port_poly : ComputableInPolyTime prepareOnePort G (encOption (encPair N Gs)) := by
  let mapArg := (snd G N).prod prepared_at_poly
  exact optionMapWithInput (f := fun q root => (root,preparedAt q root)) find_one_port_poly mapArg

theorem prepare_one_port_exact {q : Network} {r : Nat} {parts : List Network}
    (h : prepareOnePort q = some (r,parts)) :
    2 ≤ (outsideParts q r).length ∧ (CutPays q.1 q.2 ↔ ∀ b ∈ parts, CutPays b.1 b.2) := by
  cases found : findOnePort q with
  | none => simp [prepareOnePort,found] at h
  | some root =>
    have equal := Option.some.inj (by simpa only [prepareOnePort,found,Option.map_some] using h :
      some (root,preparedAt q root) = some (r,parts))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    have selected := List.find?_some (p := separatesAt q) found
    exact ⟨of_decide_eq_true selected,prepared_at_exact q root⟩

def examplePath : Network := ([(0,1),(1,1),(2,1)],[((0,1),2),((1,2),2)])

theorem one_port_routing_controls :
    findOnePort examplePath = some 1 ∧
    prepareOnePort examplePath =
      some (1,[([(1,2),(0,1)],[((0,1),2)]), ([(1,2),(1,1)],[]), ([(1,2),(2,1)],[((1,2),2)])]) := by
  constructor <;> rfl

#print axioms parts_at_poly
#print axioms prepare_one_port_poly
#print axioms prepare_one_port_exact
#print axioms one_port_routing_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
