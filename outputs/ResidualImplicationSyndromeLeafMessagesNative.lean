import ResidualImplicationSyndromeLeafMessages

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)

set_option maxHeartbeats 3850000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev Ps := BatchBinary.encRow
private abbrev S := encPair G C
private abbrev Ss := encList S
private abbrev BB := encPair B B
private abbrev M := encPair B Ps
private abbrev O := encOption M
private abbrev OB := encOption B
private abbrev J := encPair S Ns
private abbrev Js := encList J
private abbrev V := encPair S N
private abbrev D := encPair J Ps
private abbrev W := encPair Ps S

private theorem pin_poly (bit : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => pin p.1 p.2 bit) V S := by
  let lit := (snd S N).prod (const (encOut := B) bit)
  exact Ground.rewrite_poly.comp ((fst S N).prod (cons' lit (const (encOut := Ps) [])))

private theorem scalar_poly :
    ComputableInPolyTime (fun p : Nat × (Bool × Bool) => scalar p.1 p.2) (encPair N BB) M := by
  let x := snd N BB
  let v := fst N BB
  let unit := (const (encOut := B) true).prod
    (cons' (v.prod x.snd') (const (encOut := Ps) []))
  exact ((beq x.fst' x.snd').ite'
    (x.fst'.prod (const (encOut := Ps) [])) unit).of_enc_eq
    (fun p => by rcases p with ⟨v,l,h⟩; cases l <;> cases h <;> rfl)

private theorem singleton_report_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × Nat =>
      (Partition.solve k (pin p.1 p.2 false)).bind fun l =>
        (Partition.solve k (pin p.1 p.2 true)).map fun h => scalar p.2 (l,h)) V O := by
  let run := Partition.solve_poly k
  let low := run.comp (pin_poly false)
  let high := (run.comp (pin_poly true)).comp (fst V B)
  let pack := scalar_poly.comp
    (((fst (encPair V B) B).fst'.snd').prod
      ((fst (encPair V B) B).snd'.prod (snd (encPair V B) B)))
  let both := optionMapWithInput (f := fun (p : (Query × Nat) × Bool) h => scalar p.1.2 (p.2,h))
    high pack
  refine (optionElimWithInput (body := fun (p : Query × Nat) l =>
    (Partition.solve k (pin p.1 p.2 true)).map fun h => scalar p.2 (l,h))
    low (const none) both).of_enc_eq ?_
  intro p
  simp only [Function.comp_apply]
  cases Partition.solve k (pin p.1 p.2 false) <;> rfl

theorem report_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × Names => report k p.1 p.2) J O := by
  let ns := snd S Ns
  let run := (Partition.solve_poly k).comp (fst S Ns)
  let empty := optionMapWithInput (f := fun (_ : Query × Names) b => (b,([] : Clause Nat)))
    run ((snd J B).prod (const (encOut := Ps) []))
  let onlyOne := unary_le' ((length_list N).comp ns) (const (encOut := U) 1)
  let v := listGetDWithInput ns (const (encOut := U) 0) 0
  let single := (singleton_report_poly k).comp ((fst S Ns).prod v)
  refine (((listIsEmpty (encA := N) (encL := Ns)).comp ns).ite' empty
    (onlyOne.ite' single (const none))).of_enc_eq ?_
  rintro ⟨q,names⟩
  rcases names with _ | ⟨v,_ | ⟨w,tail⟩⟩
  · rfl
  · rfl
  · rfl

private theorem scope_poly : ComputableInPolyTime scope Ss Ns := by
  exact (flatMapWithInput (f := fun (_ : List Query) p => names p)
    (id' (encIn := Ss)) (SharedFrame.names_poly.comp (snd Ss S))).of_enc_eq (fun _ => rfl)

private theorem boundary_poly :
    ComputableInPolyTime (fun p : Query × Names => boundary p.1 p.2) J Ns := by
  let ns := (AutarkyProfile.dedup_poly N).comp (SharedFrame.names_poly.comp (fst S Ns))
  exact filterWithInput (test := fun (p : Query × Names) v => p.2.contains v)
    ns (contains (fst J N).snd' (snd J N))

private theorem touches_poly :
    ComputableInPolyTime (fun p : Query × Literal Nat => touches p.1 p.2) (encPair S L) B :=
  contains (SharedFrame.names_poly.comp (fst S L)) (snd S L).fst'

private theorem incoming_poly :
    ComputableInPolyTime (fun p : Clause Nat × Query => incoming p.2 p.1) W Ps :=
  filterWithInput (test := fun (p : Clause Nat × Query) l => touches p.2 l)
    (fst Ps S) (touches_poly.comp ((fst W L).snd'.prod (snd W L)))

private theorem bypass_poly :
    ComputableInPolyTime (fun p : Clause Nat × Query => bypass p.2 p.1) W Ps :=
  filterWithInput (test := fun (p : Clause Nat × Query) l => !touches p.2 l)
    (fst Ps S) (bool_not.comp (touches_poly.comp ((fst W L).snd'.prod (snd W L))))

private theorem attach_poly :
    ComputableInPolyTime (fun p : Clause Nat × Query => attach p.2 p.1) W S := by
  let units := (map (cons' (id' (encIn := L)) (const (encOut := Ps) []))).comp (fst Ps S)
  exact (snd Ps S).fst'.prod (listAppend' units (snd Ps S).snd')

theorem dispatch_poly (k : Nat) :
    ComputableInPolyTime (fun p : Job × Clause Nat => dispatch k p.1 p.2) D O := by
  let input := fst J Ps
  let pins := snd J Ps
  let read := pins.prod input.fst'
  let withPins := attach_poly.comp ((incoming_poly.comp read).prod input.fst')
  let result := (report_poly k).comp (withPins.prod (boundary_poly.comp input))
  let fresh := snd D M
  let outside := bypass_poly.comp ((fst D M).snd'.prod (fst D M).fst'.fst')
  exact optionMapWithInput (f := fun (p : Job × Clause Nat) msg =>
    (msg.1,msg.2 ++ bypass p.1.1 p.2)) result (fresh.fst'.prod (listAppend' fresh.snd' outside))

theorem advance_poly (k : Nat) :
    ComputableInPolyTime (fun p : Status × Job => advance k p.1 p.2) (encPair O J) O := by
  let Y := encPair O J
  let st := snd Y M
  let compute := (dispatch_poly k).comp ((fst Y M).snd'.prod st.snd')
  refine (optionElimWithInput (body := fun (w : Status × Job) (s : Message) =>
    if s.1 then dispatch k w.2 s.2 else some s)
    (fst O J) (const none) (st.fst'.ite' compute ((optionSome M).comp st))).of_enc_eq ?_
  intro p
  unfold advance
  cases p.1 <;> rfl

theorem program_poly : ComputableInPolyTime program Ss Js := by
  let SU := encPair S U
  let item := snd Ss SU
  let after := unary_succ.comp item.snd'
  let suffix := (dropUnary (encA := S) (encL := Ss)).comp ((fst Ss SU).prod after)
  let job := item.fst'.prod (scope_poly.comp suffix)
  exact (mapWithInput (f := fun (qs : List Query) (p : Query × Nat) =>
    (p.1,scope (qs.drop (p.2+1)))) (zipIdx S) job).of_enc_eq
    (fun qs => congrArg Js (program_indexed qs))

private theorem dispatch_bits {k : Nat} (j : Job) (ps : Clause Nat) :
    (O (dispatch k j ps)).length ≤ (O (some (true,ps))).length + 4*(J j).length + 8 := by
  unfold dispatch
  cases h : report k (attach j.1 (incoming j.1 ps)) (boundary j.1 j.2) with
  | none => simp only [Option.map_none,encOption_none,encOption_some,length_encPair,List.length_cons, List.length_nil]
            omega
  | some msg =>
    have unchanged : (Ps (bypass j.1 ps)).length ≤ (Ps ps).length :=
      length_encList_sublist L List.filter_sublist
    have limit : (Ps msg.2).length ≤ 4*(J j).length + 8 := by
      rcases report_size h with empty | ⟨l,one,used⟩
      · rw [empty]
        change ([] : List Bool).length ≤ _
        simp
      · have localSize := length_le_encList_of_mem N (boundary_mem.mp used).2
        have outsideSize := length_le_encPair_right S Ns j
        have lengthBound : (N l.1).length ≤ (J j).length := localSize.trans outsideSize
        have oneSize : (Ps [l]).length = 4*(N l.1).length + 5 := by
          change (encList (encPair N B) [l]).length = _
          simp only [encList_cons,encList_nil,List.length_append,length_frame,length_encPair,
            List.length_nil,encBool_apply,List.length_cons]
          omega
        rw [one,oneSize]
        omega
    rcases msg with ⟨valid,pins⟩
    change (Ps pins).length ≤ 4*(J j).length+8 at limit
    change (Ps (pins ++ bypass j.1 ps)).length + 4 ≤ (Ps ps).length + 4 + 4*(J j).length + 8
    change (encList L (pins ++ bypass j.1 ps)).length + 4 ≤ _
    rw [encList_append,List.length_append]
    change (Ps pins).length + (Ps (bypass j.1 ps)).length + 4 ≤ _
    omega

private theorem advance_bits (k : Nat) (st : Status) (j : Job) :
    (O (advance k st j)).length ≤ (O st).length + 4*(J j).length + 8 := by
  rcases st with _ | ⟨b,ps⟩
  · change (O none).length ≤ _
    omega
  · cases b
    · change (O (some (false,ps))).length ≤ _
      omega
    · exact dispatch_bits j ps

private theorem fold_bits (k : Nat) (js : List Job) (st : Status) :
    (O (js.foldl (advance k) st)).length ≤ (O st).length + 8*(Js js).length := by
  induction js generalizing st with
  | nil => simp
  | cons j js ih =>
    have one := advance_bits k st j
    have rest := ih (advance k st j)
    have size : (Js (j::js)).length = 2*(J j).length + 1 + (Js js).length := by
      simp only [encList_cons,List.length_append,length_frame]
    rw [List.foldl_cons,size]
    omega

private theorem execute_poly (k : Nat) : ComputableInPolyTime
    (fun js : List Job => js.foldl (advance k) (some (true,[]))) Js O := by
  have initSize : (O (some (true,[]))).length = 4 := rfl
  refine foldl (encA := J) (encL := Js) (encBA := encPair O J) (encS := encPair Js O)
    (encO := encOption (encPair Js O)) (step := advance k)
    (id' (encIn := Js)) (const (encOut := O) (some (true,[]))) (advance_poly k)
    (L := fun s => 19*s+10) (by fun_prop) ?_ ?_ ?_
  · intro js
    have count := SizedListEncoding.length_le (encA := J) (encL := Js) js
    omega
  · intro js i inside
    have argument : (J js[i]).length ≤ (Js js).length :=
      length_le_encList_of_mem J (List.getElem_mem inside)
    have kept := length_encList_sublist J (List.take_sublist i js)
    have bound := fold_bits k (js.take i) (some (true,[]))
    rw [initSize] at bound
    rw [length_encPair]
    change (Js (js.take i)).length ≤ (Js js).length at kept
    change 2*(O ((js.take i).foldl (advance k) (some (true,[])))).length +
      1 + (J js[i]).length ≤ 19*(Js js).length+10
    omega
  · intro js i _
    have remainder := length_encList_sublist J (List.drop_sublist i js)
    have kept := length_encList_sublist J (List.take_sublist i js)
    have bound := fold_bits k (js.take i) (some (true,[]))
    rw [initSize] at bound
    rw [length_encPair]
    change (Js (js.take i)).length ≤ (Js js).length at kept
    change (Js (js.drop i)).length ≤ (Js js).length at remainder
    change 2*(Js (js.drop i)).length + 1 +
      (O ((js.take i).foldl (advance k) (some (true,[])))).length ≤ 19*(Js js).length+10
    omega

theorem decide_poly (k : Nat) : ComputableInPolyTime (decide k) Ss OB :=
  optionMapWithInput (f := fun (_ : List Query) (msg : Message) => msg.1)
    ((execute_poly k).comp program_poly) (snd Ss M).fst'

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages
