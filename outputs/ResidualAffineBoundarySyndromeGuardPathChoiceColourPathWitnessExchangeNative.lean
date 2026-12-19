import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeSearch
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)

set_option maxHeartbeats 1500000
set_option maxRecDepth 5400

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encPair N N
private abbrev Ks := encList K
private abbrev O := encOption Ks
private abbrev Q := encRequest
private abbrev G := encSystem
private abbrev ON := encOption N
private abbrev E := encPair K ON
private abbrev Es := encList E
private abbrev W := encPair ON Ks
private abbrev Lookup := encPair Es N
private abbrev Context := encPair Q (encPair Ks N)
private abbrev EX := encPair (encPair Q Ks) K

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem outgoing_poly :
    ComputableInPolyTime (fun p : (Query × Picks) × Pick => outgoing p.1.1 p.1.2 p.2) EX Es := by
  let q := fst (encPair Q Ks) K
  let old := q.snd'
  let pick := snd (encPair Q Ks) K
  let e := equationAt_poly.comp (q.fst'.prod pick)
  let finish := free_poly.comp (q.fst'.fst'.prod ((rowsAt_poly.comp q).prod e))
  let single := cons' (pick.prod (const (encOut := ON) none)) (const [])
  let Slot := encPair K U
  let left := fst EX Slot
  let right := snd EX Slot
  let remove := erase_poly.comp ((old.comp left).prod right.snd')
  let test := free_poly.comp ((q.fst'.fst'.comp left).prod
    ((rowsAt_poly.comp ((q.fst'.comp left).prod remove)).prod (e.comp left)))
  let feasible := filterWithInput
    (test := fun (p : (Query × Picks) × Pick) (slot : Pick × Nat) => free p.1.1.1 (rowsAt p.1.1 (p.1.2.eraseIdx slot.2))
      (equationAt p.1.1 p.2)) ((zipIdx K).comp old) test
  let emit := (pick.comp left).prod ((optionSome N).comp right.fst'.fst')
  let alternatives := mapWithInput
    (f := fun (p : (Query × Picks) × Pick) (slot : Pick × Nat) => (p.2,some slot.1.1)) feasible emit
  exact finish.ite single alternatives

attribute [local irreducible] ComputableInPolyTime encPair encList outgoing choices in
theorem edges_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => edges p.1 p.2.1 p.2.2) Context Es := by
  let q := fst Q (encPair Ks N)
  let tail := snd Q (encPair Ks N)
  let initial := choices_poly.comp (q.prod tail.snd')
  let root := fst Context K
  let p := snd Context K
  let former := flatMapWithInput (f := fun (x : Query × Picks × Nat) (k : Pick) => choices x.1 k.1)
    tail.fst' (choices_poly.comp (root.fst'.prod p.fst'))
  let arg : ComputableInPolyTime (fun a : (Query × Picks × Nat) × Pick => ((a.1.1,a.1.2.1),a.2))
      (encPair Context K) EX := (root.fst'.prod root.snd'.fst').prod p
  let scan : ComputableInPolyTime
      (fun a : (Query × Picks × Nat) × Pick => outgoing a.1.1 a.1.2.1 a.2) (encPair Context K) Es :=
    outgoing_poly.comp arg
  exact flatMapWithInput (f := fun (x : Query × Picks × Nat) (k : Pick) => outgoing x.1 x.2.1 k)
    (listAppend' initial former) scan

private theorem mark_poly :
    ComputableInPolyTime (fun p : Edges × Nat => mark p.1 p.2) Lookup (encOption E) := by
  let left := fst Lookup E
  let right := snd Lookup E
  exact findWithInput (test := fun (p : Edges × Nat) e => e.1.1 == p.2)
    (fst Es N) (beq right.fst'.fst' left.snd')

theorem known_poly :
    ComputableInPolyTime (fun p : Edges × Nat => known p.1 p.2) Lookup B := by
  let run := optionElimWithInput (encC := B) (body := fun (_ : Edges × Nat) (_ : Edge) => true)
    mark_poly (const false) (const true)
  exact run.of_enc_eq (fun p => by cases h : mark p.1 p.2 <;> simp [known,h])

private theorem reaches_poly :
    ComputableInPolyTime (fun p : Edges × Edge => reachesMarked p.1 p.2) (encPair Es E) B := by
  let P := encPair Es E
  exact optionElimWithInput (body := fun (p : Edges × Edge) r => known p.1 r) (snd Es E).snd' (const true)
    (known_poly.comp ((fst P N).fst'.prod (snd P N)))

theorem extend_poly :
    ComputableInPolyTime (fun p : Edges × Edges => extend p.1 p.2) (encPair Es Es) Es := by
  let P := encPair Es Es
  let p := fst P E
  let e := snd P E
  let has := contains p.snd' e
  let earlier := known_poly.comp (p.snd'.prod e.fst'.fst')
  let ready := reaches_poly.comp (p.snd'.prod e)
  exact filterWithInput (test := fun (p : Edges × Edges) e =>
      p.2.contains e || (!known p.2 e.1.1 && reachesMarked p.2 e)) (fst Es Es)
    (bool_or' has (bool_and' (bool_not.comp earlier) ready))

theorem close_poly : ComputableInPolyTime close Es Es := by
  exact iterateWith_of_bounded_growth id' (length_list E) (const []) extend_poly
    PolyBounded.self (fun pool seen => (length_encList_sublist E (extend_sublist pool seen)).trans
      (Nat.le_add_left _ _))

private theorem step_poly :
    ComputableInPolyTime (fun p : Edges × Walk => step p.1 p.2) (encPair Es W) W := by
  let P := encPair Es W
  let arg := (fst P N).fst'.prod (snd P N)
  let run : ComputableInPolyTime (fun p : Edges × Walk => p.2.1.bind (mark p.1)) P (encOption E) :=
    (optionElimWithInput (body := fun (p : Edges × Walk) r => mark p.1 r) (snd Es W).fst'
      (const none) (mark_poly.comp arg)).of_enc_eq (fun p => by cases p.2.1 <;> rfl)
  let pick := snd P E
  let old := (fst P E).snd'.snd'
  let execute := optionElimWithInput (body := fun (p : Edges × Walk) (e : Edge) => (e.2,e.1 :: p.2.2))
    run (snd Es W) (pick.snd'.prod (cons' pick.fst' old))
  exact execute.of_enc_eq (fun p => by cases hit : p.2.1.bind (mark p.1) <;> simp [step,hit])

private theorem step_bound (pool : Edges) (st : Walk) :
    (W (step (close pool) st)).length ≤ (W st).length + (2*(Es (close pool)).length+3) := by
  rcases step_shape (close pool) st with same | ⟨e,he,eq⟩
  · rw [same]
    omega
  · rw [eq,length_encPair,length_encPair]
    simp only [Ks,encList_cons,List.length_append,length_frame]
    have full := length_le_encList_of_mem E he
    rw [length_encPair] at full
    change _ ≤ (encList E (close pool)).length at full
    change _ ≤ _ + (2*(encList E (close pool)).length+3)
    omega

theorem follow_poly :
    ComputableInPolyTime (fun p : Edges × Nat => follow p.1 p.2) Lookup W := by
  let marked := close_poly.comp (fst Es N)
  let slots := (length_list E).comp (fst Es N)
  let init := ((optionSome N).comp (snd Es N)).prod (const (encOut := Ks) [])
  have growth : PolyBounded (fun p : Edges × Nat => (Lookup p).length)
      (fun p => 2*(Es (close p.1)).length+3) :=
    ((PolyBounded.const 2).mul marked.polyBounded_length).add (.const 3)
  exact iterateWith_of_bounded_growth marked slots init step_poly growth
    (fun p s => step_bound p.1 s)

private theorem finish_poly :
    ComputableInPolyTime (fun p : Picks × Walk => if p.2.1.isNone then
      some (p.2.2 ++ p.1.filter (fun k => !((p.2.2.map Prod.fst).contains k.1))) else none)
    (encPair Ks W) O := by
  let P := encPair Ks W
  let first := (snd Ks W).fst'
  let changed := (snd Ks W).snd'
  let test := optionElimWithInput (encC := B) (body := fun (_ : Picks × Walk) (_ : Nat) => false)
    first (const true) (const false)
  let keep : ComputableInPolyTime (fun p : (Picks × Walk) × Pick =>
      !((p.1.2.2.map Prod.fst).contains p.2.1)) (encPair P K) B := by
    let names := (map (fst N N)).comp (changed.comp (fst P K))
    exact bool_not.comp (contains names (snd P K).fst')
  let retained := filterWithInput
    (test := fun (p : Picks × Walk) (k : Pick) => !((p.2.2.map Prod.fst).contains k.1)) (fst Ks W) keep
  let payload := (optionSome Ks).comp (listAppend' changed retained)
  exact (test.ite payload (const none)).of_enc_eq (fun p => by cases p.2.1 <;> rfl)

theorem replaceAlong_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => replaceAlong p.1 p.2.1 p.2.2) Context O :=
  finish_poly.comp ((snd Q (encPair Ks N)).fst'.prod
    (follow_poly.comp (edges_poly.prod (snd Q (encPair Ks N)).snd')))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem validate_poly :
    ComputableInPolyTime (fun p : (Query × Picks × Nat) × Picks =>
      p.2.length ≤ p.1.1.2.length && (p.2.all fun k => (catalog p.1.1).contains k) &&
        independent p.1.1.1 (rowsAt p.1.1 p.2)) (encPair Context Ks) B := by
  let P := encPair Context Ks
  let q := (fst Context Ks).fst'
  let chosen := snd Context Ks
  let count := (length_list _).comp q.snd'
  let size := unary_le' ((length_list K).comp chosen) count
  let check := contains ((catalog_poly.comp q).comp (fst P K)) (snd P K)
  let offered := allWithInput (test := fun (p : (Query × Picks × Nat) × Picks) k =>
    (catalog p.1.1).contains k) chosen check
  let indep := independent_poly.comp (q.fst'.prod (rowsAt_poly.comp (q.prod chosen)))
  exact bool_and' (bool_and' size offered) indep

theorem augment_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => augment p.1 p.2.1 p.2.2) Context O := by
  let out := ((optionSome Ks).comp (snd Context Ks))
  let run := optionElimWithInput (body := fun (p : Query × Picks × Nat) xs =>
    if xs.length ≤ p.1.2.length && (xs.all fun k => (catalog p.1).contains k) &&
      independent p.1.1 (rowsAt p.1 xs) then some xs else none)
    replaceAlong_poly (const none) (validate_poly.ite out (const none))
  exact run.of_enc_eq (fun p => by cases hit : replaceAlong p.1 p.2.1 p.2.2 <;> simp [augment,hit,Option.filter])

attribute [local irreducible] ComputableInPolyTime encPair encList encOption augment in
private theorem tick_poly :
    ComputableInPolyTime (fun p : (Query × Option Picks) × Nat => tick p.1.1 p.1.2 p.2)
      (encPair (encPair Q O) U) O := by
  let P := encPair (encPair Q O) U
  let prev := fst P Ks
  let source := (fst (encPair Q O) U).snd'
  let input := prev.fst'.fst'.prod ((snd P Ks).prod (unary_to_binary.comp prev.snd'))
  have run : ComputableInPolyTime (fun p : (Query × Option Picks) × Nat =>
      p.1.2.elim none (fun xs => augment p.1.1 xs p.2)) P O :=
    optionElimWithInput (body := fun (p : (Query × Option Picks) × Nat) (xs : Picks) =>
      augment p.1.1 xs p.2) source (const none) (augment_poly.comp input)
  exact run.of_enc_eq (fun p => by cases p.1.2 <;> simp [tick])

def stateBound (q : Query) : Nat :=
  1 + q.2.length * (2*(Ks (catalog q)).length+1)

theorem tick_bound (q : Query) (st : Option Picks) (r : Nat) :
    (O (tick q st r)).length ≤ stateBound q := by
  cases st with
  | none => simp [tick,stateBound,O,encOption_none]
  | some old =>
    cases hit : augment q old r with
    | none => simp [tick,hit,stateBound,O,encOption_none]
    | some out =>
      obtain ⟨count,offered,_⟩ := augment_limits hit
      have width := length_encList_le K out (fun p hp => length_le_encList_of_mem K (offered p hp))
      have room := width.trans (Nat.mul_le_mul_right (2*(Ks (catalog q)).length+1) count)
      change (Ks out).length ≤ _ at room
      simp only [tick,Option.bind_some,hit,O,encOption_some,List.length_cons,stateBound]
      omega

theorem build_poly : ComputableInPolyTime build Q O := by
  let count := (length_list _).comp (snd encSystem encBank)
  have days : ComputableInPolyTime (fun q : Query => List.range q.2.length) Q (encList U) :=
    (unary_range' count).of_enc_eq (fun _ => by simp)
  have size : PolyBounded (fun q : Query => (Q q).length) stateBound :=
    (PolyBounded.const 1).add (count.polyBounded.mul
      (((PolyBounded.const 2).mul catalog_poly.polyBounded_length).add (.const 1)))
  exact foldlWithInput_of_bounded_growth (encA := U) (encL := encList U) (encB := O)
    (list := fun q => List.range q.2.length) (step := tick) (growth := stateBound)
    (const (some [])) ⟨days,tick_poly,inferInstance,inferInstance⟩
    ⟨size,fun q st r _ => (tick_bound q st r).trans (Nat.le_add_left _ _)⟩

theorem certificate_poly : ComputableInPolyTime certificate Q B := by
  let check := optionElimWithInput (body := fun (q : Query) ps => verified q ps)
    build_poly (const false) verified_poly
  let consistent := XORSAT.computableInPolyTime_solve.comp (fst encSystem encBank)
  exact (bool_and' consistent check).of_enc_eq (fun q => by cases hit : build q <;> simp [certificate,hit])

theorem attempt_poly : ComputableInPolyTime attempt Q (encOption B) :=
  certificate_poly.ite (const (some true)) Witness.attempt_poly

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
