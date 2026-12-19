import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBoundedFree

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.BoundedFree

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL (Clause)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev K := encList N
private abbrev F := encForm
private abbrev T := encTriple
private abbrev Q := encPair F E
private abbrev A := encPair F (encPair E K)
private abbrev P := encPair Q E
private abbrev D := encPair P K
private abbrev O := encOption Q
private abbrev C := encList (encPair N B)
private abbrev G := encList E

theorem rowEval_read_poly :
    ComputableInPolyTime (fun p : Clause Nat × Triple => rowEval p.2 (UniformAutarky.read p.1))
      (encPair C T) B := by
  let table := fst C T
  let row := snd C T
  have value {get : Clause Nat × Triple → Nat} (p : ComputableInPolyTime get (encPair C T) N) :=
    UniformAutarky.read_poly.comp (table.prod p)
  exact bool_or' (beq (value row.fst') (value row.snd'.fst')) (beq (value row.fst') (value row.snd'.snd'))

theorem trial_poly (word : List Bool) : ComputableInPolyTime (fun t => trial t word) A B := by
  let cfg := snd F (encPair E K)
  let p := cfg.fst'
  let names := cfg.snd'
  have payload := (zip N B).comp (names.prod (const word))
  have table := cons' (p.fst'.prod (const true)) (cons' (p.snd'.prod (const false)) payload)
  exact allWith rowEval_read_poly table (fst F (encPair E K))

theorem freeTest_poly (limit : Nat) : ComputableInPolyTime (freeTest limit) A B := by
  let p := (snd F (encPair E K)).fst'
  have phase : ComputableInPolyTime (oppositeTest limit) A B :=
    anyConst (ConsequenceClosure.shortWords [false,true] limit) (fun word _ => trial_poly word)
  exact bool_or' (beq p.fst' p.snd') phase

theorem proposal_poly (limit : Nat) :
    ComputableInPolyTime (fun p : (Query × Ends) × Names => proposal limit p.1.1 p.1.2 p.2) D O := by
  let cfg := fst P K
  let query := cfg.fst'
  let ports := cfg.snd'
  let scope := snd P K
  have rows := Ports.body_poly.comp (query.fst'.prod scope)
  have keys := (AutarkyProfile.dedup_poly N).comp scope
  have empty : ComputableInPolyTime (List.isEmpty : Form → Bool) F B := by fun_prop
  have nonempty := bool_not.comp (empty.comp rows)
  have short := unary_le' ((length_list N).comp keys) (const limit)
  have test := (freeTest_poly limit).comp (rows.prod (ports.prod keys))
  have yes := bool_and' nonempty (bool_and' short test)
  have reduce := Closure.summarized_poly.comp ((query.prod (ports.prod scope)).prod (const true))
  exact yes.ite ((optionSome Q).comp reduce) (const none)

private theorem keys_poly : ComputableInPolyTime Closure.keys Q K := by
  let pins := snd F E
  exact (AutarkyProfile.dedup_poly N).comp
    (cons' pins.fst' (cons' pins.snd' (Pivot.names_poly.comp (fst F E))))

theorem portPairs_poly : ComputableInPolyTime portPairs Q G := by
  let param := fst (encPair Q N) N
  have rest : ComputableInPolyTime
      (fun p : Query × Nat => (Closure.keys p.1).map fun b => (p.2,b)) (encPair Q N) G :=
    mapWithInput (f := fun (p : Query × Nat) b => (p.2,b)) (keys_poly.comp (fst Q N))
      (param.snd'.prod (snd (encPair Q N) N))
  exact flatMapWithInput (f := fun (q : Query) a => (Closure.keys q).map fun b => (a,b)) keys_poly rest

theorem pairProposal_poly (limit : Nat) :
    ComputableInPolyTime (fun p : Query × Ends => pairProposal limit p.1 p.2) P O :=
  Closure.firstAvailable_poly.comp
    (mapWithInput (f := fun (p : Query × Ends) c => proposal limit p.1 p.2 c)
      Bundle.withinPins_poly (proposal_poly limit))

theorem select_poly (limit : Nat) : ComputableInPolyTime (select limit) Q O :=
  Closure.firstAvailable_poly.comp
    (mapWithInput (f := fun q p => pairProposal limit q p) portPairs_poly (pairProposal_poly limit))

private theorem step_poly (limit : Nat) : ComputableInPolyTime (step limit) Q Q := by
  have run := optionElimWithInput (body := fun (_ : Query) (out : Query) => out)
    (select_poly limit) id' (snd Q Q)
  exact run.of_enc_eq (fun q => by cases h : select limit q <;> simp [step,h])

private theorem step_bits (limit : Nat) (q : Query) : (Q (step limit q)).length ≤ (Q q).length := by
  cases h : select limit q with
  | none => simp [step,h]
  | some out =>
    rw [step,h,Option.getD_some]
    obtain ⟨p,_,inside,_,hit⟩ := selected_scope h
    obtain ⟨_,_,rfl⟩ := proposal_result hit
    exact Closure.summarized_bits q p inside true

theorem core_poly (limit : Nat) : ComputableInPolyTime (core limit) Q Q :=
  iterate_of_bounded_growth ((length_list T).comp (fst F E)) id' (step_poly limit) (growth := 0)
    (fun q => by simpa only [Nat.add_zero] using step_bits limit q)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.BoundedFree
