import AffineConditionalSyndromeSharedCutAnswer

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev W := encBits
private abbrev U := encUnary
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev K := encPair W (encPair BS BS)
private abbrev H := encPair W S
private abbrev J := encPair K H
private abbrev O := encOption B

theorem normalize_poly : ComputableInPolyTime normalize K K := by
  let target := fst W (encPair BS BS)
  let rows := snd W (encPair BS BS)
  let m := length_bits.comp target
  let anchor : ComputableInPolyTime DensePair.anchor S W := headD (encA := W) []
  let all := listAppend' rows.fst' rows.snd'
  let delta := bitsXorWithInput m (cons' target ((map anchor).comp all))
  exact delta.prod ((FiberMass.normalized_poly.comp (m.prod rows.fst')).prod
    (FiberMass.normalized_poly.comp (m.prod rows.snd')))

private abbrev Frame := Nat × Options × Options
private abbrev F := encPair U (encPair S S)

theorem contribution_poly :
    ComputableInPolyTime (fun p : Frame × Bits => contribution p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair F W) W := by
  let A := encPair F W
  let D := encPair W B
  let x := snd F W
  let frame := fst F W
  let basis := frame.snd'.snd'
  let flags := bitsToList.comp (BasisComponents.coordinates_poly.comp (basis.prod x))
  let words := (ComputableInPolyTime.zip W B).comp (basis.prod flags)
  let arg := fst A D
  let item := snd A D
  let outside := bool_not.comp (inSpan_poly.comp (arg.fst'.snd'.fst'.prod item.fst'))
  let chosen := filterWithInput (test := fun (p : Frame × Bits) (v : Bits × Bool) =>
      v.2 && !inSpan p.1.2.1 v.1) words (bool_and' item.snd' outside)
  exact bitsXorWithInput frame.fst' ((map (fst W B)).comp chosen)

theorem rank_poly : ComputableInPolyTime rank S U :=
  (length_list W).comp DensePair.hull_poly

attribute [local irreducible] contribution in
theorem propose_poly : ComputableInPolyTime propose K H := by
  let P := encPair F (encPair W S)
  let raw := snd W (encPair BS BS)
  let t := fst W (encPair BS BS)
  let m := length_bits.comp t
  let left := (flatten W).comp raw.fst'
  let right := (flatten W).comp raw.snd'
  let gen := DensePair.hull_poly.comp (listAppend' right left)
  let staged := (m.prod (right.prod gen)).prod (t.prod left)
  let frame := fst F (encPair W S)
  let payload := snd F (encPair W S)
  let split := contribution_poly.comp (frame.prod payload.fst')
  let ctx := fst P W
  let v := snd P W
  let picked := contribution_poly.comp (ctx.fst'.prod v)
  let residue := twoXor_poly.comp (ctx.fst'.fst'.prod (v.prod picked))
  have values := mapWithInput (f := fun (p : Frame × Bits × Options) x =>
    listXor p.1.1 [x,contribution p.1.1 p.1.2.1 p.1.2.2 x]) payload.snd' residue
  exact (split.prod (DensePair.hull_poly.comp values)).comp staged

private theorem rightOrigin_poly :
    ComputableInPolyTime (fun p : Cut × Interface => rightOrigin p.1 p.2) J W := by
  let target := (fst K H).fst'
  exact twoXor_poly.comp ((length_bits.comp target).prod (target.prod (snd K H).fst'))

attribute [local irreducible] rank rightOrigin in
theorem validate_poly : ComputableInPolyTime (fun p : Cut × Interface => validate p.1 p.2) J B := by
  let q := fst K H
  let bit := snd K H
  let m := length_bits.comp q.fst'
  let L := (flatten W).comp q.snd'.fst'
  let R := (flatten W).comp q.snd'.snd'
  let correctW := decide_eq' (length_bits.comp bit.fst') m
  let passL := inSpan_poly.comp (L.prod bit.fst')
  let passR := inSpan_poly.comp (R.prod rightOrigin_poly)
  let ctx := fst J W
  let x := snd J W
  let wide := decide_eq' (length_bits.comp x) (m.comp ctx)
  let inL := inSpan_poly.comp ((L.comp ctx).prod x)
  let inR := inSpan_poly.comp ((R.comp ctx).prod x)
  let shared := allWithInput (test := fun (p : Cut × Interface) w =>
    decide (w.length = p.1.1.length) && inSpan p.1.2.1.flatten w && inSpan p.1.2.2.flatten w)
    bit.snd' (bool_and' (bool_and' wide inL) inR)
  let checkRank := decide_eq' (unary_add' (rank_poly.comp L) (rank_poly.comp R))
    (unary_add' (rank_poly.comp (listAppend' L R)) (rank_poly.comp bit.snd'))
  exact bool_and' (bool_and' (bool_and' (bool_and' correctW passL) passR) shared) checkRank

private theorem addDirection_poly :
    ComputableInPolyTime (fun p : Nat × Bits × Options => addDirection p.1 p.2.1 p.2.2)
      (encPair U (encPair W S)) S := by
  let Q := encPair U (encPair W S)
  let rhs := snd U (encPair W S)
  let args := fst Q W
  let w := snd Q W
  let x := twoXor_poly.comp (args.fst'.prod (args.snd'.fst'.prod w))
  exact listAppend' rhs.snd' (mapWithInput (f := fun (p : Nat × Bits × Options) y =>
    listXor p.1 [p.2.1,y]) rhs.snd' x)

attribute [local irreducible] addDirection in
theorem enumerate_poly (k : Nat) :
    ComputableInPolyTime (fun p : Nat × Options => enumerate p.1 k p.2) (encPair U S) S := by
  let m := fst U S
  let xs := snd U S
  let init := cons' ((bitsReplicate false).comp m) (const [])
  induction k with
  | zero => exact init
  | succ k ih =>
    let head := (headD (encA := W) []).comp xs
    let tail := (listTail W).comp xs
    let transformed := addDirection_poly.comp (m.prod (head.prod (ih.comp (m.prod tail))))
    exact (((listIsEmpty' W).comp xs).ite init transformed).of_enc_eq (fun p => by
      rcases p with ⟨n,words⟩
      cases words <;> rfl)

private theorem endpoints_poly :
    ComputableInPolyTime (fun p : (Cut × Interface) × Bits => endpoints p.1.1 p.1.2 p.2)
      (encPair J W) (encPair W W) := by
  let args := fst J W
  let bit := snd J W
  let m := length_bits.comp args.fst'.fst'
  let a := args.snd'.fst'
  let b := rightOrigin_poly.comp args
  exact (twoXor_poly.comp (m.prod (a.prod bit))).prod (twoXor_poly.comp (m.prod (b.prod bit)))

private theorem both_poly : ComputableInPolyTime (fun p : Option Bool × Option Bool => both p.1 p.2)
    (encPair O O) O := by
  let yes := const (encIn := encPair O O) (encOut := O) (some true)
  let no := const (encIn := encPair O O) (encOut := O) (some false)
  let a := fst O O
  let b := snd O O
  let stopped := bool_or' (beq a no) (beq b no)
  let reached := bool_and' (beq a yes) (beq b yes)
  exact stopped.ite no (reached.ite yes (const none))

theorem anyReply_poly : ComputableInPolyTime anyReply (encList O) O := by
  let input := id' (encIn := encList O)
  let yes := const (encIn := encList O) (encOut := O) (some true)
  let pending := const (encIn := encList O) (encOut := O) none
  exact (contains input yes).ite yes ((contains input pending).ite pending (const (some false)))

attribute [local irreducible] endpoints in
theorem answer_poly : ComputableInPolyTime (fun p : (Cut × Interface) × Bits => answer p.1.1 p.1.2 p.2)
    (encPair J W) O := by
  let rows := (fst J W).fst'.snd'
  let bits := endpoints_poly
  let left := BasisComponents.solve_poly.comp (bits.fst'.prod rows.fst')
  let right := BasisComponents.solve_poly.comp (bits.snd'.prod rows.snd')
  exact both_poly.comp (left.prod right)

attribute [local irreducible] answer validate anyReply in
theorem withInterface_poly (k : Nat) :
    ComputableInPolyTime (fun p : Cut × Interface => withInterface k p.1 p.2) J O := by
  let m := length_bits.comp (fst K H).fst'
  let directions := (snd K H).snd'
  let fits := unary_le' ((length_list W).comp directions) (const k)
  let list := (enumerate_poly k).comp (m.prod directions)
  have results := mapWithInput (f := fun (p : Cut × Interface) h => answer p.1 p.2 h) list answer_poly
  exact (bool_and' fits validate_poly).ite (anyReply_poly.comp results) (const none)

attribute [local irreducible] withInterface propose normalize in
theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) K O := by
  let split := normalize_poly
  let options := (flatten W).comp (listAppend' split.snd'.fst' split.snd'.snd')
  let enough := inSpan_poly.comp (options.prod split.fst')
  let hints := propose_poly.comp split
  exact enough.ite ((withInterface_poly k).comp (split.prod hints)) (const (some false))

theorem cutAt_poly : ComputableInPolyTime (fun p : Instance × Nat => cutAt p.1 p.2)
    (encPair I U) K := by
  let p := fst I U
  let arg := p.snd'.prod (snd I U)
  exact p.fst'.prod (((takeUnary S).comp arg).prod ((dropUnary (encA := S)).comp arg))

theorem positions_poly : ComputableInPolyTime positions I (encList U) :=
  (map unary_succ).comp (range.comp (unary_sub' ((length_list S).comp (snd W BS)) (const 1)))

attribute [local irreducible] attempt cutAt in
private theorem firstCut_poly (k : Nat) : ComputableInPolyTime (firstCut k) I (encOption U) :=
  findWithInput (test := fun q i => (attempt k (cutAt q i)).isSome) positions_poly
    (optionIsSome ((attempt_poly k).comp cutAt_poly))

attribute [local irreducible] firstCut attempt cutAt in
theorem scan_poly (k : Nat) : ComputableInPolyTime (scan k) I O := by
  let prog := optionElimWithInput (body := fun q i => attempt k (cutAt q i))
    (firstCut_poly k) (const none) ((attempt_poly k).comp cutAt_poly)
  exact prog.of_enc_eq (fun q => by unfold scan; cases firstCut k q <;> rfl)

attribute [local irreducible] scan in
theorem solve_poly : ComputableInPolyTime solve I O := by
  let prog := optionElimWithInput (body := fun (_ : Instance) (v : Bool) => some v)
    (scan_poly 1) BasisComponents.solve_poly ((optionSome B).comp (snd I B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases scan 1 q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.SharedSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := SharedCut.solve (Closure.closed ms)

theorem attempt_sound {ms : Menus} (nd : (allEdges ms).Nodup) {b : Bool}
    (got : attempt ms = some b) : b = true ↔ ∃ bits p, Fits (select ms bits) p :=
  (SharedCut.solve_sound got).trans (Closure.closed_exact nd)

theorem attempt_retains {ms : Menus} {v : Bool} (prior : Closure.BasisSplit.attempt ms = some v) :
    attempt ms = some v := SharedCut.solve_retains prior

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  SharedCut.solve_poly.comp Closure.closed_poly

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact (attempt_sound nd out).trans ((exists_congr fun bits => (learn_none nd bits).symm).trans
    (learnThreeSAT_exact f))

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF encCNF O := by
  unfold attemptCNF
  exact attempt_poly.comp menusFor_poly

theorem P_eq_NP_if_total (total : ∀ f, ∃ b, attemptCNF f = some b)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (attemptCNF f).getD false)
    (optionGetDWithInput attemptCNF_poly (const false)) _ encoding
  intro f
  obtain ⟨v,hv⟩ := total f
  simpa only [hv,Option.getD_some] using attemptCNF_sound hv

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.SharedSplit

