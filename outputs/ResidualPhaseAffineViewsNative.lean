import ResidualPhaseAffineViews
import ResidualPhaseAffineMixedNative

namespace CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations Board encNames encEqn encSystem)

abbrev encDefinition := encPair encNat encEqn
abbrev encDefinitions := encList encDefinition
abbrev encState := encPair encDefinitions MixedAffine.encState
abbrev encInput := MixedAffine.encQuery
private abbrev encStep := encPair (encPair encNames encState) encNat

private theorem choose_poly : ComputableInPolyTime (fun p : Equations × Nat => choose p.1 p.2)
    (encPair encSystem encNat) (encOption encEqn) := by
  let args := encPair encSystem encNat
  have row := encAffineEquation_vars_polyTime encNat (snd args encEqn)
  exact findWithInput (test := fun (p : Equations × Nat) e => e.vars.contains p.2)
    (fst encSystem encNat) (contains row (fst args encEqn).snd')

private theorem advance_poly : ComputableInPolyTime (fun p : (List Nat × State) × Nat => advance p.1.1 p.1.2 p.2)
    encStep (encOption encState) := by
  let state := (fst (encPair encNames encState) encNat).snd'
  let ns := (fst (encPair encNames encState) encNat).fst'
  let v := snd (encPair encNames encState) encNat
  have chosen := choose_poly.comp (state.snd'.fst'.prod v)
  have next := AffineRows.step_poly.comp ((ns.prod state.snd'.fst').prod v)
  let context := fst encStep encEqn
  have push := cons' ((v.comp context).prod (snd encStep encEqn)) (state.fst'.comp context)
  have build := push.prod ((next.prod state.snd'.snd').comp context)
  have machine := optionElimWithInput (body := fun (p : (List Nat × State) × Nat) e => some
    ((p.2,e)::p.1.2.1,(AffineRows.step p.1.1 p.2 p.1.2.2.1,p.1.2.2.2))) chosen (const none)
      ((optionSome encState).comp build)
  exact machine.of_enc_eq (fun p => by
    simp only [advance,Function.comp_apply]
    cases choose p.1.2.2.1 p.2 <;> rfl)

private theorem start_poly : ComputableInPolyTime start MixedAffine.encState encState := by
  let old := fst encSystem encSplit
  have n := (AffineRows.labels_poly.comp old).prod old
  exact (const ([] : List Definition)).prod ((AffineRows.normalize_poly.comp n).prod (snd encSystem encSplit))

def foldStep (ns : List Nat) (s : Option State) (v : Nat) : Option State := s.bind fun st => advance ns st v

private theorem foldStep_poly : ComputableInPolyTime
    (fun p : (List Nat × Option State) × Nat => foldStep p.1.1 p.1.2 p.2)
    (encPair (encPair encNames (encOption encState)) encNat) (encOption encState) := by
  let arg := encPair (encPair encNames (encOption encState)) encNat
  let src := fst arg encState
  let body := advance_poly.comp ((src.fst'.fst'.prod (snd arg encState)).prod src.snd')
  have machine := optionElimWithInput (body := fun (p : (List Nat × Option State) × Nat) s => advance p.1.1 s p.2)
    (fst (encPair encNames (encOption encState)) encNat).snd' (const none) body
  exact machine.of_enc_eq (fun p => by unfold foldStep; cases p.1.2 <;> rfl)

private theorem fold_none (ns : List Nat) (vs : List Nat) : vs.foldl (foldStep ns) none = none := by
  induction vs with
  | nil => rfl
  | cons v rest ih => exact ih

private theorem fold_walk (ns : List Nat) (s : State) (vs : List Nat) :
    vs.foldl (foldStep ns) (some s) = walk ns s vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v rest ih =>
    cases found : advance ns s v <;> simp [walk,foldStep,found,fold_none,ih]

def Recorded (ns : List Nat) (defs : List Definition) : Prop :=
  ∀ r ∈ defs, r.2.vars.Sublist ns ∧ r.1 ∈ r.2.vars

private theorem definition_size {ns : List Nat} {r : Definition}
    (ok : r.2.vars.Sublist ns) (used : r.1 ∈ r.2.vars) :
    (encDefinition r).length ≤ 3 * (encNames ns).length + 2 := by
  have incl : [r.1].Sublist ns := List.singleton_sublist.mpr (ok.subset used)
  have nameBits := length_encList_sublist encNat incl
  have names := length_encList_sublist encNat ok
  change (encNames [r.1]).length ≤ (encNames ns).length at nameBits
  change (encNames r.2.vars).length ≤ (encNames ns).length at names
  simp only [encNames,encList_cons,length_frame,List.length_append,encList_nil,List.length_nil,Nat.add_zero] at nameBits
  rw [length_encPair,encAffineEquation_apply,length_encPair]
  simp only [encBool_apply,List.length_cons,List.length_nil]
  change 2 * (encNat r.1).length + 1 + (2*(encNames r.2.vars).length+1+1) ≤ _
  change 2 * (encNat r.1).length + 1 ≤ (encNames ns).length at nameBits
  omega

theorem trace_size {ns : List Nat} {defs : List Definition} (ok : Recorded ns defs) :
    (encDefinitions defs).length ≤ defs.length * (6 * (encNames ns).length + 5) := by
  induction defs with
  | nil => simp
  | cons r rest ih =>
    have first := definition_size (ok r List.mem_cons_self).1 (ok r List.mem_cons_self).2
    have tail := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    change ((encList encDefinition) rest).length ≤ _ at tail
    simp only [encList_cons,List.length_append,length_frame,List.length_cons] at ⊢
    rw [Nat.succ_mul rest.length (6 * (encNames ns).length + 5)]
    omega

def sizeLimit (q : MixedAffine.State × List Nat) : Nat :=
  let names := (encNames (XORSAT.labels q.1.1)).length
  2 * (q.2.length * (6 * names + 5)) + 2 * (q.1.1.length * (4 * names + 5)) + ((encSplit q.1.2).length + 3)

set_option maxHeartbeats 1300000 in
private theorem project_certified : ComputableInPolyTime project encInput (encOption encState) ∧
    ∀ q, (encOption encState (project q)).length ≤ sizeLimit q := by
  let old := fst MixedAffine.encState encNames
  let source := old.fst'
  let keep := old.snd'
  let names := AffineRows.labels_poly.comp source
  let order := snd MixedAffine.encState encNames
  have steps : PolyBounded (fun q : MixedAffine.State × List Nat => (encInput q).length) (fun q => q.2.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using
      ((length_list encNat).comp order).polyBounded_length
  have count : PolyBounded (fun q : MixedAffine.State × List Nat => (encInput q).length) (fun q => q.1.1.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using
      ((length_list encEqn).comp source).polyBounded_length
  have cap : PolyBounded (fun q => (encInput q).length) sizeLimit :=
    (((PolyBounded.const 2).mul (steps.mul
      (((PolyBounded.const 6).mul names.polyBounded_length).add (PolyBounded.const 5)))).add
    ((PolyBounded.const 2).mul (count.mul
      (((PolyBounded.const 4).mul names.polyBounded_length).add (PolyBounded.const 5))))).add
    (keep.polyBounded_length.add (PolyBounded.const 3))
  let inv (q : MixedAffine.State × List Nat) (used : List Nat) (now : Option State) :=
    ∀ s, now = some s → Recorded (XORSAT.labels q.1.1) s.1 ∧ s.1.length ≤ used.length ∧
      Board (XORSAT.labels q.1.1) s.2.1 ∧ s.2.1.length ≤ q.1.1.length ∧ s.2.2 = q.1.2
  have base (q : MixedAffine.State × List Nat) : inv q [] (some (start q.1)) := by
    intro s h
    obtain rfl := Option.some.inj h
    exact ⟨fun r hr => (List.not_mem_nil hr).elim,le_rfl,AffineRows.normalize_board _ _,
      AffineRows.normalize_length _ _,rfl⟩
  have keepInv (q : MixedAffine.State × List Nat) (used : List Nat) (now : Option State) (v : Nat)
      (_ : (used ++ [v]).IsPrefix q.2) (old : inv q used now) :
      inv q (used ++ [v]) (foldStep (XORSAT.labels q.1.1) now v) := by
    intro next hit
    cases now with
    | none => simp [foldStep] at hit
    | some s =>
      have h : advance (XORSAT.labels q.1.1) s v = some next := hit
      obtain ⟨p,selected,rfl⟩ := advance_spec h
      obtain ⟨hp,hv⟩ := choose_spec selected
      obtain ⟨defs,len,board,rows,split⟩ := old s rfl
      refine ⟨?_,?_,AffineRows.step_board v board,(AffineRows.step_length ..).trans rows,split⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | tail
        · exact ⟨board p hp,hv⟩
        · exact defs r tail
      · simpa only [List.length_cons,List.length_append,List.length_nil,Nat.zero_add] using Nat.succ_le_succ len
  have bound (q : MixedAffine.State × List Nat) (used : List Nat) (now : Option State)
      (seen : used.IsPrefix q.2) (old : inv q used now) : (encOption encState now).length ≤ sizeLimit q := by
    unfold sizeLimit
    cases now with
    | none => simp
    | some s =>
      obtain ⟨defs,len,board,rows,split⟩ := old s rfl
      have logSize := (trace_size defs).trans (Nat.mul_le_mul_right _ (len.trans seen.length_le))
      have rowSize := (AffineRows.board_size board).trans (Nat.mul_le_mul_right _ rows)
      simp only [encOption_some,List.length_cons,length_encPair,encState,MixedAffine.encState,split]
      omega
  have machine := foldlWith_spec (step := foldStep) names order ((optionSome encState).comp (start_poly.comp old))
    foldStep_poly inv base keepInv cap bound
  have shape (q : MixedAffine.State × List Nat) :
      q.2.foldl (foldStep (XORSAT.labels q.1.1)) (some (start q.1)) = project q :=
    fold_walk (XORSAT.labels q.1.1) (start q.1) q.2
  refine ⟨machine.1.of_enc_eq (fun q => congrArg (encOption encState) (shape q).symm),fun q => ?_⟩
  rw [← shape q]
  exact bound q q.2 _ ⟨[],by simp⟩ (machine.2 q)

theorem project_poly : ComputableInPolyTime project encInput (encOption encState) := project_certified.1

theorem project_size (q : MixedAffine.State × List Nat) : (encOption encState (project q)).length ≤ sizeLimit q :=
  project_certified.2 q

theorem transform_poly : ComputableInPolyTime transform (encPair encSplit encNames) (encOption encState) :=
  project_poly.comp ((MixedAffine.detach_poly.comp (fst encSplit encNames)).prod (snd encSplit encNames))

theorem attachHeader_poly : ComputableInPolyTime (fun p : State × CNF Nat => attachHeader p.1 p.2)
    (encPair encState encCNF) encState := by
  let s := fst encState encCNF
  let f := snd encState encCNF
  let old := s.snd'.snd'
  let headers := (listAppend' old.fst'.fst' f).prod old.fst'.snd'
  exact s.fst'.prod (s.snd'.fst'.prod (headers.prod old.snd'))

end CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.trace_size
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.project_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.project_size
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.transform_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.attachHeader_poly
