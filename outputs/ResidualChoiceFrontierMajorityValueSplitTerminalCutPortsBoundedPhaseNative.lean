import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBoundedPhase

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.BoundedPhase

open SignedSharing (Form encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev K := encList N
private abbrev L := encList K
private abbrev F := encForm
private abbrev Q := encPair F E
private abbrev P := encPair Q E
private abbrev D := encPair P K
private abbrev O := encOption Q
private abbrev OB := encOption B
private abbrev V := encPair K OB
private abbrev S := encList V

theorem inspect_poly (limit : Nat) :
    ComputableInPolyTime (fun p : (Query × Ends) × Names => inspect limit p.1.1 p.1.2 p.2) D OB := by
  let cfg := fst P K
  let q := cfg.fst'
  let ports := cfg.snd'
  let names := snd P K
  have rows := Ports.body_poly.comp (q.fst'.prod names)
  have keys := (AutarkyProfile.dedup_poly N).comp names
  have empty : ComputableInPolyTime (List.isEmpty : Form → Bool) F B := by fun_prop
  have nonempty := bool_not.comp (empty.comp rows)
  have small := unary_le' ((length_list N).comp keys) (const limit)
  have test := (BoundedFree.freeTest_poly limit).comp (rows.prod (ports.prod keys))
  exact (bool_and' nonempty small).ite ((optionSome B).comp test) (const none)

theorem assess_poly (limit : Nat) :
    ComputableInPolyTime (fun p : (Query × Ends) × List Names => assess limit p.1.1 p.1.2 p.2)
      (encPair P L) S := by
  let arg := fst (encPair P L) K
  let inside := snd (encPair P L) K
  have result := (inspect_poly limit).comp (arg.fst'.prod inside)
  exact mapWithInput
    (f := fun (p : (Query × Ends) × List Names) ns => (ns,inspect limit p.1.1 p.1.2 ns))
    (snd P L) (inside.prod result)

theorem blocked_poly : ComputableInPolyTime blocked S B := by
  have test := beq (snd K OB) (const (some false))
  exact anyWithInput (test := fun (_ : List Ticket) t => t.2 == some false) id'
    (test.comp (snd S V))

private theorem feasibleProposal_poly :
    ComputableInPolyTime (fun p : (Query × Ends) × Ticket => feasibleProposal p.1.1 p.1.2 p.2)
      (encPair P V) O := by
  let cfg := fst P V
  let ticket := snd P V
  have choose := beq ticket.snd' (const (some true))
  have run := Closure.summarized_poly.comp ((cfg.fst'.prod (cfg.snd'.prod ticket.fst')).prod (const true))
  exact choose.ite ((optionSome Q).comp run) (const none)

set_option maxHeartbeats 1200000 in
private theorem action_poly :
    ComputableInPolyTime (fun p : ((Query × Ends) × Names) × List Ticket => action p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair D S) O := by
  let data := fst D S
  let tickets := snd D S
  have neg := blocked_poly.comp tickets
  have reduce := Closure.summarized_poly.comp
    ((data.fst'.fst'.prod (data.fst'.snd'.prod data.snd')).prod (const false))
  let base := fst (encPair D S) V
  have callback := feasibleProposal_poly.comp (base.fst'.fst'.prod (snd (encPair D S) V))
  have positive := mapWithInput
    (f := fun (p : ((Query × Ends) × Names) × List Ticket) t => feasibleProposal p.1.1.1 p.1.1.2 t)
    tickets callback
  exact neg.ite ((optionSome Q).comp reduce) (Closure.firstAvailable_poly.comp positive)

theorem pairProposal_poly (limit : Nat) :
    ComputableInPolyTime (fun p : Query × Ends => pairProposal limit p.1 p.2) P O := by
  let input := fst P L
  let scopes := snd P L
  have setup := (input.prod ((flatten N).comp scopes)).prod (assess_poly limit)
  exact action_poly.comp (setup.comp (id'.prod Bundle.withinPins_poly))

theorem select_poly (limit : Nat) : ComputableInPolyTime (select limit) Q O :=
  Closure.firstAvailable_poly.comp
    (mapWithInput (f := fun q p => pairProposal limit q p) BoundedFree.portPairs_poly (pairProposal_poly limit))

private theorem step_poly (limit : Nat) : ComputableInPolyTime (step limit) Q Q := by
  have run := optionElimWithInput (body := fun (_ : Query) (out : Query) => out)
    (select_poly limit) id' (snd Q Q)
  exact run.of_enc_eq (fun q => by cases h : select limit q <;> simp [step,h])

private theorem step_bits (limit : Nat) (q : Query) : (Q (step limit q)).length ≤ (Q q).length := by
  cases h : select limit q with
  | none => simp [step,h]
  | some out =>
    rw [step,h,Option.getD_some]
    obtain ⟨ports,_,one⟩ := select_case h
    obtain ⟨inside,_,b,_,rfl⟩ := pair_cases one
    exact Closure.summarized_bits q ports _ b

theorem core_poly (limit : Nat) : ComputableInPolyTime (core limit) Q Q :=
  iterate_of_bounded_growth ((length_list encTriple).comp (fst F E)) id' (step_poly limit) (growth := 0)
    (fun q => by simpa only [Nat.add_zero] using step_bits limit q)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.BoundedPhase
