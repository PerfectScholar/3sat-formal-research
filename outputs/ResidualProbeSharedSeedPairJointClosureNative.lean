import ResidualProbeSharedSeedPairJointClosure

/-! A shared round plan and polynomial state bound for joint closure. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint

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
private abbrev Pat := encPair N E
private abbrev Es := encList E
private abbrev P := encPair Es U
private abbrev S := encPair P B
private abbrev O := encOption P

set_option maxHeartbeats 1600000

theorem loop_pins_poly : ComputableInPolyTime loopPins Es Ns := by
  let equal := beq (fst N N) (snd N N)
  let names := (map (fst N N)).comp (filter equal)
  exact (AutarkyProfile.dedup_poly N).comp names

theorem simplify_poly : ComputableInPolyTime simplify Es O := by
  let graph := fst Es P
  let leaf := snd Es P
  let fold := Folding.fold_graph_poly.comp ((fst Es Pat).prod (snd Es Pat))
  have folded := optionMapWithInput (f := fun es p => (Folding.foldGraph es p,1))
    Folding.choose_poly (fold.prod (const (encOut := U) 1))
  let noLeaf := beq leaf.snd' (const 0)
  have onOpen := (noLeaf.ite (folded.comp graph) ((optionSome P).comp leaf)).comp (id'.prod reduced_poly)
  let pins := snd Es Ns
  let hasNoLoop := (listIsEmpty' N).comp pins
  let forced := Components.drop_poly.prod ((length_list N).comp pins)
  have decideRound := (hasNoLoop.ite (onOpen.comp (fst Es Ns)) ((optionSome P).comp forced)).comp
    (id'.prod loop_pins_poly)
  exact decideRound.of_enc_eq (fun es => by simp [simplify,reduced])

theorem tick_poly : ComputableInPolyTime tick S S := by
  let state := fst S P
  let packet := snd S P
  let paid := unary_add' state.fst'.snd' packet.snd'
  have selected := (packet.fst'.prod paid).prod (const (encOut := B) false)
  have unchanged := (fst P B).prod (const (encOut := B) true)
  have run := optionElimWithInput (body := fun (q : State) r => ((r.1,q.1.2+r.2),false))
    (simplify_poly.comp (fst P B).fst') unchanged selected
  exact ((snd P B).ite (id' (encIn := S)) run).of_enc_eq (fun q => by
    cases d : q.2 <;> cases h : simplify q.1.1 <;> simp [tick,d,h])

private theorem label_bits {es : Edges} {v : Nat} (used : v ∈ vertices es) :
    (N v).length ≤ (Es es).length := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp used
  have bits := length_le_encList_of_mem E he
  change (encPair N N e).length ≤ (Es es).length at bits
  rw [length_encPair] at bits
  rcases side with h | h <;> rw [h] <;> omega

theorem state_bits (es : Edges) (i : Nat) :
    (S ((tick^[i]) ((es,0),false))).length ≤
      4*(es.length*(6*(Es es).length+3))+2*(vertices es).length+4 := by
  let state : State := (tick^[i]) ((es,0),false)
  obtain ⟨count,labels,charge⟩ := iteration_bound ((es,0),false) i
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

theorem close_poly : ComputableInPolyTime close Es P := by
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
  exact (fst P B).comp (ComputableInPolyTime.iterate fuel start tick_poly cap (fun es i _ => state_bits es i))

theorem minimum_poly : ComputableInPolyTime minimum Es (encOption U) := by
  let T := encPair Es P
  let pack := snd Es P
  let count := (fst T U).snd'.snd'
  have value := optionMapWithInput (f := fun (p : Edges × Packet) n => p.2.2+n)
    (Star.minimum_poly.comp pack.fst') (unary_add' count (snd T U))
  let original := Folding.minimum_poly.comp (fst Es P)
  have withFallback := optionElimWithInput (body := fun (_ : Edges × Packet) n => some n)
    value original ((optionSome U).comp (snd T U))
  have result := ((beq pack.snd' (const 0)).ite original withFallback).comp (id'.prod close_poly)
  exact result.of_enc_eq (fun es => by
    by_cases z : (close es).2 = 0 <;> cases h : Star.minimum (close es).1 <;>
      simp [minimum,z,h])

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
  exact (empty.comp rows).ite Folding.within_poly ((pair_only_poly.comp rest).ite result (const none))

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Joint
