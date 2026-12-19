import ResidualProbeSharedSeedPairNeighborhoodClosure

/-! Charge closed-neighborhood recognition and exact-rule iteration in bit time. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood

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
private abbrev O := encOption P
private abbrev D := encPair Es N
private abbrev X := encPair D N

set_option maxHeartbeats 1600000

private theorem around_poly : ComputableInPolyTime (fun p : Edges × Nat => around p.1 p.2) D Ns :=
  cons' (snd Es N) Components.neighbors_poly

private theorem included_poly : ComputableInPolyTime (fun p : List Nat × List Nat => p.1.all p.2.contains)
    (encPair Ns Ns) B := by
  let inPair := encPair Ns Ns
  exact allWithInput (test := fun (p : List Nat × List Nat) x => p.2.contains x)
    (fst Ns Ns) (contains (fst inPair N).snd' (snd inPair N))

theorem check_poly : ComputableInPolyTime (fun p : (Edges × Nat) × Nat => check p.1.1 p.1.2 p.2) X B := by
  let q := fst D N
  let u := q.snd'
  let v := snd D N
  let graph := q.fst'
  let firstClosed := around_poly.comp q
  let secondClosed := around_poly.comp (graph.prod v)
  let includes := included_poly.comp (firstClosed.prod secondClosed)
  let noLoop := bool_not.comp (contains (Components.neighbors_poly.comp q) u)
  exact (bool_and' (ComputableInPolyTime.bne u v) (bool_and' noLoop includes)).of_enc_eq (fun _ => rfl)

theorem targets_poly : ComputableInPolyTime (fun p : Edges × Nat => targets p.1 p.2) D Ns :=
  filterWithInput (test := fun (p : Edges × Nat) v => check p.1 p.2 v)
    (vertices_poly.comp (fst Es N)) check_poly

theorem choose_witness_poly : ComputableInPolyTime chooseWitness Es (encOption N) := by
  let ready := bool_not.comp ((listIsEmpty' N).comp targets_poly)
  exact findWithInput (test := fun (es : Edges) u => !(targets es u).isEmpty)
    vertices_poly (ready.of_enc_eq (fun _ => rfl))

theorem extra_poly : ComputableInPolyTime extra Es O := by
  have changeGraph : ComputableInPolyTime (fun p : Edges × List Nat =>
      (Pivot.drop p.1 p.2,p.2.length)) (encPair Es Ns) P :=
    Components.drop_poly.prod ((length_list N).comp (snd Es Ns))
  exact optionMapWithInput (f := fun es u => (Pivot.drop es (targets es u),(targets es u).length))
    choose_witness_poly (changeGraph.comp ((fst Es N).prod targets_poly))

theorem simplify_poly : ComputableInPolyTime simplify Es O := by
  have useOld := optionElimWithInput (body := fun (_ : Edges) q => some q) Joint.simplify_poly extra_poly
    ((optionSome P).comp (snd Es P))
  exact useOld.of_enc_eq (fun es => by cases h : Joint.simplify es <;> simp [simplify,h])

theorem step_poly {rule : Edges → Option Packet} (poly : ComputableInPolyTime rule Es O) :
    ComputableInPolyTime (step rule) S S := by
  let state := fst S P
  let packet := snd S P
  let paid := unary_add' state.fst'.snd' packet.snd'
  have selected := (packet.fst'.prod paid).prod (const (encOut := B) false)
  have unchanged := (fst P B).prod (const (encOut := B) true)
  have run := optionElimWithInput (body := fun (q : State) r => ((r.1,q.1.2+r.2),false))
    (poly.comp (fst P B).fst') unchanged selected
  exact ((snd P B).ite (id' (encIn := S)) run).of_enc_eq (fun q => by
    cases d : q.2 <;> cases h : rule q.1.1 <;> simp [step,d,h])

private theorem label_bits {es : Edges} {v : Nat} (used : v ∈ vertices es) :
    (N v).length ≤ (Es es).length := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp used
  have bits := length_le_encList_of_mem E he
  change (encPair N N e).length ≤ (Es es).length at bits
  rw [length_encPair] at bits
  rcases side with h | h <;> rw [h] <;> omega

theorem state_bits {rule : Edges → Option Packet} (valid : ValidRule rule) (es : Edges) (i : Nat) :
    (S (((step rule)^[i]) ((es,0),false))).length ≤
      4*(es.length*(6*(Es es).length+3))+2*(vertices es).length+4 := by
  let state : State := ((step rule)^[i]) ((es,0),false)
  obtain ⟨count,labels,charge⟩ := iteration_bound valid ((es,0),false) i
  have oldNames : vertices state.1.1 ⊆ vertices es := labels
  have limited (e : Nat × Nat) (he : e ∈ state.1.1) : (E e).length ≤ 3*(Es es).length+1 := by
    have left := label_bits (oldNames (vertices_iff.mpr ⟨e,he,Or.inl rfl⟩))
    have right := label_bits (oldNames (vertices_iff.mpr ⟨e,he,Or.inr rfl⟩))
    change (encPair N N e).length ≤ _
    rw [length_encPair]
    omega
  have words := length_encList_le E state.1.1 limited
  have cap : (Es state.1.1).length ≤ es.length*(6*(Es es).length+3) := by
    have upper := Nat.mul_le_mul_right (2*(3*(Es es).length+1)+1) count
    have eq : 2*(3*(Es es).length+1)+1 = 6*(Es es).length+3 := by omega
    rw [eq] at words upper
    exact words.trans upper
  change (vertices state.1.1).length+state.1.2 ≤ (vertices es).length+0 at charge
  change (S state).length ≤ _
  simp only [S,P,length_encPair,encUnary_apply,encBool_apply,List.length_replicate,List.length_singleton]
  omega

theorem run_poly {rule : Edges → Option Packet} (poly : ComputableInPolyTime rule Es O)
    (valid : ValidRule rule) : ComputableInPolyTime (run rule) Es P := by
  let size := (length_list N).comp vertices_poly
  have fuel : ComputableInPolyTime (fun es : Edges => (vertices es).length+1) Es U :=
    unary_add' size (const 1)
  have start : ComputableInPolyTime (fun es : Edges => ((es,0),false)) Es S :=
    (id'.prod (const 0)).prod (const false)
  have rows : PolyBounded (fun es => (Es es).length) (fun es => es.length) := by
    simpa only [encUnary_apply,List.length_replicate] using (length_list E).polyBounded_length
  have nodes : PolyBounded (fun es => (Es es).length) (fun es => (vertices es).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using size.polyBounded_length
  have cells := rows.mul (((PolyBounded.const 6).mul PolyBounded.self).add (.const 3))
  have cap : PolyBounded (fun es => (Es es).length)
      (fun es => 4*(es.length*(6*(Es es).length+3))+2*(vertices es).length+4) :=
    (((PolyBounded.const 4).mul cells).add ((PolyBounded.const 2).mul nodes)).add (.const 4)
  exact (fst P B).comp (ComputableInPolyTime.iterate fuel start (step_poly poly) cap
    (fun es i _ => state_bits valid es i))

theorem close_poly : ComputableInPolyTime close Es P := run_poly simplify_poly simplify_valid

theorem minimum_poly : ComputableInPolyTime minimum Es (encOption U) := by
  let T := encPair Es P
  let pack := snd Es P
  let count := (fst T U).snd'.snd'
  have value := optionMapWithInput (f := fun (p : Edges × Packet) n => p.2.2+n)
    (Star.minimum_poly.comp pack.fst') (unary_add' count (snd T U))
  let original := Joint.minimum_poly.comp (fst Es P)
  have withFallback := optionElimWithInput (body := fun (_ : Edges × Packet) n => some n)
    value original ((optionSome U).comp (snd T U))
  have result := ((beq pack.snd' (const 0)).ite original withFallback).comp (id'.prod close_poly)
  exact result.of_enc_eq (fun es => by
    by_cases z : (close es).2 = 0 <;> cases h : Star.minimum (close es).1 <;> simp [minimum,z,h])

theorem within_poly : ComputableInPolyTime within (encPair Q N) (encOption B) := by
  let Z := encPair Q N
  let rows := normalized_poly.comp (fst Q N)
  let fixed := singles_poly.comp rows
  let rest := residual_poly.comp (rows.prod fixed)
  have empty : ComputableInPolyTime (fun gs : Groups => gs.any List.isEmpty) G B :=
    anyWithInput (test := fun (_ : Groups) g => g.isEmpty) id' ((listIsEmpty' N).comp (snd G Ns))
  let cost := minimum_poly.comp (edges_poly.comp rest)
  let used := (length_list N).comp (fixed.comp (fst Z U))
  let combined := unary_add' used (snd Z U)
  have compare := binary_le' (unary_to_binary.comp combined) (fst Z U).snd'
  have result := optionMapWithInput (f := fun (q : Input × Nat) n => decide
    ((singles (normalized q.1)).length+n ≤ q.2)) cost compare
  exact (empty.comp rows).ite Joint.within_poly ((pair_only_poly.comp rest).ite result (const none))

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint.Neighborhood
