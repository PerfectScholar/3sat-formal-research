import ResidualProbeSharedSeedPairDegreeTwoClosure

/-! Charge pattern recognition, renaming, bounded iteration, and the guarded decision. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Folding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Grouped (Groups)
open Pivot (neighbors)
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
private abbrev D := encPair Es N

set_option maxHeartbeats 1800000

theorem mark_poly : ComputableInPolyTime (fun p : Edges × Nat => mark p.1 p.2) D (encOption Pat) := by
  let v := fst N Ns
  let names := snd N Ns
  let a := listGetDWithInput names (const (encOut := U) 0) (0 : Nat)
  let b := listGetDWithInput names (const (encOut := U) 1) (0 : Nat)
  let shape := beq ((length_list N).comp names) (const (encOut := U) 2)
  let diff := bool_and' (ComputableInPolyTime.bne a b)
    (bool_and' (ComputableInPolyTime.bne v a) (ComputableInPolyTime.bne v b))
  let options := (bool_and' shape diff).ite ((optionSome Pat).comp (v.prod (a.prod b))) (const none)
  have run := options.comp ((snd Es N).prod Components.neighbors_poly)
  apply run.of_enc_eq
  intro p
  cases h : neighbors p.1 p.2 with
  | nil => simp [mark,h]
  | cons x xs => cases xs with
    | nil => simp [mark,h,List.getD]
    | cons y ys => cases ys with
      | nil => simp [mark,h,List.getD,ne_eq]
      | cons z zs => simp [mark,h,List.getD]

private theorem rename_poly : ComputableInPolyTime
    (fun p : Pattern × Nat => rename p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair Pat N) N := by
  let pattern := fst Pat N
  let name := snd Pat N
  let hit := bool_or' (beq name pattern.snd'.fst') (beq name pattern.snd'.snd')
  exact (hit.ite pattern.fst' name).of_enc_eq (fun p => by simp [rename])

theorem fold_graph_poly : ComputableInPolyTime
    (fun p : Edges × Pattern => foldGraph p.1 p.2) (encPair Es Pat) Es := by
  let X := encPair Es Pat
  let pattern := (fst X E).snd'
  let edge := snd X E
  have removeCenter := Components.drop_poly.comp
    ((fst Es Pat).prod (cons' (snd Es Pat).fst' (const ([] : List Nat))))
  have replace := (rename_poly.comp (pattern.prod edge.fst')).prod (rename_poly.comp (pattern.prod edge.snd'))
  exact mapWithInput (f := fun (p : Edges × Pattern) e =>
    (rename p.2.1 p.2.2.1 p.2.2.2 e.1,rename p.2.1 p.2.2.1 p.2.2.2 e.2))
    removeCenter (replace.of_enc_eq (fun _ => rfl))

theorem choose_poly : ComputableInPolyTime choose Es (encOption Pat) := by
  have first : ComputableInPolyTime findCenter Es (encOption N) :=
    findWithInput (test := fun (es : Edges) v => (mark es v).isSome)
      vertices_poly (optionIsSome mark_poly)
  have choosePattern := optionElimWithInput (body := mark) first (const none) mark_poly
  exact choosePattern.of_enc_eq (fun es => by cases h : findCenter es <;> simp [choose,h])

theorem tick_poly : ComputableInPolyTime tick S S := by
  let state := fst S Pat
  let selected := snd S Pat
  let quotient := fold_graph_poly.comp (state.fst'.fst'.prod selected)
  let paid := unary_add' state.fst'.snd' (const 1)
  have successful := (quotient.prod paid).prod (const (encOut := B) false)
  have unchanged := (fst P B).prod (const (encOut := B) true)
  have run := optionElimWithInput (body := fun (q : State) p => ((foldGraph q.1.1 p,q.1.2+1),false))
    (choose_poly.comp (fst P B).fst') unchanged (successful.of_enc_eq (fun _ => rfl))
  exact ((snd P B).ite (id' (encIn := S)) run).of_enc_eq (fun q => by
    cases d : q.2 <;> cases h : choose q.1.1 <;> simp [tick,d,h])

private theorem label_bits {es : Edges} {x : Nat} (seen : x ∈ vertices es) :
    (N x).length ≤ (Es es).length := by
  obtain ⟨e,he,ends⟩ := vertices_iff.mp seen
  have size := length_le_encList_of_mem E he
  change (encPair N N e).length ≤ (Es es).length at size
  rw [length_encPair] at size
  rcases ends with h | h <;> rw [h] <;> omega

private theorem list_bits (es : Edges) (cap : Nat) (limits : ∀ e ∈ es,(E e).length ≤ cap) :
    (Es es).length ≤ es.length*(2*cap+1) := by
  induction es with
  | nil => simp [Es,encList_nil]
  | cons e rest ih =>
    have head := limits e List.mem_cons_self
    have tail := ih (fun f hf => limits f (List.mem_cons_of_mem _ hf))
    simp only [Es,encList_cons,List.length_append,length_frame,List.length_cons,Nat.succ_mul] at tail ⊢
    omega

theorem state_bits (es : Edges) (i : Nat) :
    (S ((tick^[i]) ((es,0),false))).length ≤
      4*(es.length*(6*(Es es).length+3))+2*(vertices es).length+4 := by
  let state : State := (tick^[i]) ((es,0),false)
  obtain ⟨edgesLimit,labels,charge⟩ := iteration_bound ((es,0),false) i
  have oldNames : vertices state.1.1 ⊆ vertices es := labels
  have words := list_bits state.1.1 (3*(Es es).length+1) (fun e he => by
    have left := label_bits (oldNames (vertices_iff.mpr ⟨e,he,Or.inl rfl⟩))
    have right := label_bits (oldNames (vertices_iff.mpr ⟨e,he,Or.inr rfl⟩))
    change (encPair N N e).length ≤ _
    rw [length_encPair]
    omega)
  have cap : (Es state.1.1).length ≤ es.length*(6*(Es es).length+3) := by
    have bounded := Nat.mul_le_mul_right (2*(3*(Es es).length+1)+1) edgesLimit
    have eq : 2*(3*(Es es).length+1)+1 = 6*(Es es).length+3 := by omega
    rw [eq] at words bounded
    exact words.trans bounded
  change (vertices state.1.1).length+2*state.1.2 ≤ (vertices es).length+2*0 at charge
  change (S state).length ≤ _
  simp only [S,P,length_encPair,encUnary_apply,encBool_apply,List.length_replicate,List.length_singleton]
  omega

theorem saturate_poly : ComputableInPolyTime saturate Es P := by
  have size := (length_list N).comp vertices_poly
  have count : ComputableInPolyTime fuel Es U :=
    unary_add' (unary_div' size (const 2)) (const 1)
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
  exact (fst P B).comp (ComputableInPolyTime.iterate count start tick_poly cap (fun es i _ => state_bits es i))

theorem prepared_poly : ComputableInPolyTime prepared Es P := by
  let initial := Closure.close_poly
  let packed := (snd Es U).prod (saturate_poly.comp (fst Es U))
  let after := snd U P
  have final := after.fst'.prod (unary_add' (fst U P) after.snd')
  exact (final.comp (packed.comp initial)).of_enc_eq (fun _ => rfl)

theorem minimum_poly : ComputableInPolyTime minimum Es (encOption U) := by
  let T := encPair Es P
  let pack := snd Es P
  let count := (fst T U).snd'.snd'
  have value := optionMapWithInput (f := fun (p : Edges × Packet) n => p.2.2+n)
    (Closure.minimum_poly.comp pack.fst') (unary_add' count (snd T U))
  let original := Closure.minimum_poly.comp (fst Es P)
  have withFallback := optionElimWithInput (body := fun (_ : Edges × Packet) n => some n)
    value original ((optionSome U).comp (snd T U))
  have result := ((beq pack.snd' (const 0)).ite original withFallback).comp (id'.prod prepared_poly)
  exact result.of_enc_eq (fun es => by
    by_cases z : (prepared es).2 = 0 <;> cases h : Closure.minimum (prepared es).1 <;>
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
  exact (empty.comp rows).ite Closure.within_poly ((pair_only_poly.comp rest).ite result (const none))

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Folding
