import ResidualBinarySaturation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! A native machine bound for the entire saturation, including all rejected probes. -/
namespace CanonicalResidual.LocalBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev encLit := encPair encNat encBool
private abbrev encRow := encList encLit
abbrev encState : State ↪ List Bool := encPair encCNF encCNF

private theorem row_size {b : CNF Nat} {r short : Clause Nat} (picked : tryRow b r = some short) :
    (encRow short).length ≤ (encRow r).length := by
  rcases r with _ | ⟨a,_ | ⟨c,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩ <;> simp only [tryRow,reduceCtorEq] at picked
  cases ab : probe b a c d <;> cases ac : probe b a d c <;> cases bc : probe b c d a <;>
    simp [shorten,ab,ac,bc] at picked <;> subst short <;>
    simp only [length_encList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega

private def bits (s : State) : Nat := (encCNF s.1).length + (encCNF s.2).length

private def weight (r : Clause Nat) : Nat := 2*(encRow r).length+1

private theorem bits_cons (r : Clause Nat) (f : CNF Nat) :
    (encCNF (r :: f)).length = weight r + (encCNF f).length := by
  change (encList encRow (r :: f)).length = _ + (encList encRow f).length
  simp only [length_encList,weight,List.map_cons,List.sum_cons]

private theorem insert_bits (s : State) (r : Clause Nat) : bits (insertRow s r) ≤ bits s + weight r := by
  unfold insertRow
  cases chosen : tryRow s.1 r with
  | none =>
    simp only [bits,bits_cons]
    omega
  | some short =>
    have shorter := row_size chosen
    simp only [bits,bits_cons,weight]
    omega

private theorem fold_bits (rows : CNF Nat) (s : State) :
    bits (rows.foldl insertRow s) ≤ bits s + (encCNF rows).length := by
  induction rows generalizing s with
  | nil => simp
  | cons r rest ih =>
    have step := insert_bits s r
    have next := ih (insertRow s r)
    simp only [List.foldl_cons,bits_cons]
    omega

theorem sweep_bits (s : State) : bits (sweep s) ≤ bits s := by
  have h := fold_bits s.2 (s.1,[])
  change (encCNF (s.2.foldl insertRow (s.1,[])).1).length +
    (encList encRow (s.2.foldl insertRow (s.1,[])).2.reverse).length ≤ _
  rw [length_encList_reverse]
  change bits (s.2.foldl insertRow (s.1,[])) ≤ bits s
  have empty : (encCNF ([] : CNF Nat)).length = 0 := rfl
  simpa [bits,empty] using h

private theorem split_bits (f : CNF Nat) : bits (start f) = (encCNF f).length := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    change (encCNF ((r :: rest).filter isBinary)).length +
      (encCNF ((r :: rest).filter (fun d => !isBinary d))).length = _
    change (encCNF (rest.filter isBinary)).length +
      (encCNF (rest.filter (fun d => !isBinary d))).length = _ at ih
    cases keep : isBinary r <;> simp only [List.filter_cons,keep, Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true,bits_cons] <;> omega

private theorem tryRow_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => tryRow p.1 p.2)
      (encPair encCNF encRow) (encOption encRow) := by
  have size : ComputableInPolyTime (fun r : Clause Nat => decide (r.length = 3)) encRow encBool := by
    fun_prop
  have read (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD i (0,false)) encRow encLit := by
    simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))
  let code (p : CNF Nat × Clause Nat) : Input :=
    (p.1,p.2.getD 0 (0,false),p.2.getD 1 (0,false),p.2.getD 2 (0,false))
  have last := snd encCNF encRow
  have fields : ComputableInPolyTime code (encPair encCNF encRow) encInput :=
    (fst encCNF encRow).prod (((read 0).comp last).prod (((read 1).comp last).prod ((read 2).comp last)))
  have guarded := (size.comp last).ite (shorten_poly.comp fields) (const none)
  apply guarded.of_enc_eq
  rintro ⟨base, _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩⟩ <;> rfl

private theorem insert_poly :
    ComputableInPolyTime (fun p : State × Clause Nat => insertRow p.1 p.2)
      (encPair encState encRow) encState := by
  have picked : ComputableInPolyTime (fun p : State × Clause Nat => tryRow p.1.1 p.2)
      (encPair encState encRow) (encOption encRow) :=
    tryRow_poly.comp (((fst encState encRow).fst').prod (snd encState encRow))
  have stay : ComputableInPolyTime (fun p : State × Clause Nat => (p.1.1,p.2 :: p.1.2))
      (encPair encState encRow) encState := by
    change ComputableInPolyTime _ (encPair encState encRow) (encPair encCNF (encList encRow))
    fun_prop
  have move : ComputableInPolyTime (fun p : (State × Clause Nat) × Clause Nat => (p.2 :: p.1.1.1,p.1.1.2))
      (encPair (encPair encState encRow) encRow) encState := by
    change ComputableInPolyTime _ (encPair (encPair encState encRow) encRow) (encPair (encList encRow) encCNF)
    fun_prop
  apply (optionElimWithInput (body := fun p short => (short :: p.1.1,p.1.2))
    picked stay move).of_enc_eq
  intro s
  cases h : tryRow s.1.1 s.2 <;> simp [insertRow,h]

theorem sweep_poly : ComputableInPolyTime sweep encState encState := by
  have init : ComputableInPolyTime (fun s : State => (s.1,([] : CNF Nat))) encState encState :=
    (fst encCNF encCNF).prod (const [])
  have candidates : ComputableInPolyTime (fun s : State => s.2) encState (encList encRow) :=
    snd encCNF encCNF
  have step : ComputableInPolyTime (fun p : (Bool × State) × Clause Nat => insertRow p.1.2 p.2)
      (encPair (encPair encBool encState) encRow) encState :=
    insert_poly.comp (((fst (encPair encBool encState) encRow).snd').prod (snd _ _))
  have bound : PolyBounded (fun s : State => (encState s).length)
      (fun s => 4*(encState s).length+2) := (PolyBounded.const 4 |>.mul .self).add (.const 2)
  have fold := foldlWith_of_bounded_growth (step := fun (_ : Bool) => insertRow)
    (const false) candidates init step bound (fun input state row member => by
      have rowLen := SizedListEncoding.length_elem_le (encA := encRow) (encL := encList encRow)
        input.2 row member
      change (encRow row).length ≤ (encCNF input.2).length at rowLen
      unfold insertRow
      cases found : tryRow state.1 row with
      | none =>
        simp only [encState,length_encPair,bits_cons,weight]
        omega
      | some short =>
        have smaller := row_size found
        simp only [encState,length_encPair,bits_cons,weight]
        omega)
  have restore : ComputableInPolyTime (fun s : State => (s.1,s.2.reverse)) encState encState := by
    change ComputableInPolyTime _ encState (encPair encCNF (encList encRow))
    fun_prop
  exact restore.comp fold

theorem start_poly : ComputableInPolyTime start encCNF encState := by
  have test : ComputableInPolyTime isBinary encRow encBool := by unfold isBinary; fun_prop
  have fwd : ComputableInPolyTime (fun f : CNF Nat => f.filter isBinary) encCNF encCNF :=
    filterWithInput id' (test.comp (snd encCNF encRow))
  have back : ComputableInPolyTime (fun f : CNF Nat => f.filter (fun r => !isBinary r)) encCNF encCNF :=
    filterWithInput id' ((bool_not.comp test).comp (snd encCNF encRow))
  exact fwd.prod back

theorem saturate_poly : ComputableInPolyTime saturate encCNF encState := by
  have count : ComputableInPolyTime (fun f : CNF Nat => f.length+1) encCNF encUnary := by fun_prop
  have bound : PolyBounded (fun f : CNF Nat => (encCNF f).length)
      (fun f => 2*(encCNF f).length+1) := (PolyBounded.const 2 |>.mul .self).add (.const 1)
  exact (iterate_spec count start_poly sweep_poly (fun f _ s => bits s ≤ (encCNF f).length)
    (fun f => (split_bits f).le) (fun _ _ s _ h => (sweep_bits s).trans h) bound
    (fun _ _ s _ h => by
      rw [encState,length_encPair]
      unfold bits at h
      omega)).1

end CanonicalResidual.LocalBinary

#print axioms CanonicalResidual.LocalBinary.saturate_poly
