import ResidualProbeSharedSeedPairLeafClosure

/-! The leaf fixed point uses polynomially bounded state and a unary round counter. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Grouped (Groups)
open Function

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := Grouped.encNames
private abbrev G := Grouped.encGroups
private abbrev Q := encPair G Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev P := encPair Es U
private abbrev S := encPair P B

set_option maxHeartbeats 1600000

theorem advance_poly : ComputableInPolyTime advance S S := by
  let prior := fst P B
  let prepared := prior.snd'.prod (reduced_poly.comp prior.fst')
  let extra := (snd U P).snd'
  let updated := unary_add' (fst U P) extra
  let write := ((snd U P).fst'.prod updated).prod (beq extra (const 0))
  exact ((snd P B).ite (id' (encIn := S)) (write.comp prepared)).of_enc_eq
    (fun q => by cases b : q.2 <;> simp [advance,b])

theorem close_poly : ComputableInPolyTime close Es P := by
  have fuel : ComputableInPolyTime (fun es : Edges => es.length+1) Es U :=
    unary_add' (length_list E) (const 1)
  let init : Edges → State := fun es => ((es,0),false)
  have start : ComputableInPolyTime init Es S :=
    (id'.prod (const 0)).prod (const false)
  have nodes : PolyBounded (fun es => (Es es).length) (fun es => (vertices es).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      ((length_list N).comp vertices_poly).polyBounded_length
  have envelope : PolyBounded (fun es => (Es es).length)
      (fun es => 4*(Es es).length+2*(vertices es).length+4) :=
    (((PolyBounded.const 4).mul PolyBounded.self).add ((PolyBounded.const 2).mul nodes)).add (.const 4)
  have run := ComputableInPolyTime.iterate fuel start advance_poly envelope (fun es i _ => by
    let cur := (advance^[i]) (init es)
    have bits : (Es cur.1.1).length ≤ (Es es).length :=
      length_encList_sublist E (iterate_sublist (init es) i)
    have count := iterate_vertex_charge (init es) i
    change (vertices cur.1.1).length + cur.1.2 ≤ (vertices es).length + 0 at count
    change (S cur).length ≤ 4*(Es es).length+2*(vertices es).length+4
    simp only [S,P,length_encPair,encUnary_apply,encBool_apply,List.length_replicate,List.length_singleton]
    omega)
  exact (fst P B).comp run

theorem minimum_poly : ComputableInPolyTime minimum Es (encOption U) := by
  let T := encPair Es P
  let record := snd Es P
  let count := (fst T U).snd'.snd'
  have value := optionMapWithInput (f := fun (p : Edges × Packet) n => p.2.2+n)
    (Star.minimum_poly.comp record.fst') (unary_add' count (snd T U))
  let earlier := Leaves.minimum_poly.comp (fst Es P)
  have withFallback := optionElimWithInput (body := fun (_ : Edges × Packet) n => some n)
    value earlier ((optionSome U).comp (snd T U))
  have result := ((beq record.snd' (const 0)).ite earlier withFallback).comp (id'.prod close_poly)
  exact result.of_enc_eq (fun es => by
    by_cases empty : (close es).2 = 0 <;> cases h : Star.minimum (close es).1 <;>
      simp [minimum,empty,h])

theorem within_poly : ComputableInPolyTime within (encPair Q N) (encOption B) := by
  let Z := encPair Q N
  let rows := normalized_poly.comp (fst Q N)
  let fixed := singles_poly.comp rows
  let remaining := residual_poly.comp (rows.prod fixed)
  have empty : ComputableInPolyTime (fun gs : Groups => gs.any List.isEmpty) G B :=
    anyWithInput (test := fun (_ : Groups) g => g.isEmpty) id' ((listIsEmpty' N).comp (snd G Ns))
  let bound := minimum_poly.comp (edges_poly.comp remaining)
  let used := (length_list N).comp (fixed.comp (fst Z U))
  let combined := unary_add' used (snd Z U)
  have compare := binary_le' (unary_to_binary.comp combined) (fst Z U).snd'
  have answer := optionMapWithInput (f := fun (q : Input × Nat) d => decide
    ((singles (normalized q.1)).length+d ≤ q.2)) bound compare
  exact (empty.comp rows).ite Leaves.within_poly ((pair_only_poly.comp remaining).ite answer (const none))

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure
