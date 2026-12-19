import ResidualAffinePhaseMaskPlaneSolver
import ResidualAffinePhaseMaskSeedBinaryNative
import ResidualUniqueAutarky

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PlaneWords

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open TwoTerminal (Names)
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev A := encList K
private abbrev P := encPair K K
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev D := encList G
private abbrev C := encCNF
private abbrev Q := encQuery
private abbrev F := encOption C
private abbrev O := encOption B
private abbrev H := encPair K (encPair A D)
private abbrev Front := encPair K G
private abbrev Layout := encPair K A
private abbrev Search := encPair K (encPair A G)
private abbrev M := encPair B B
private abbrev Params := encPair K (encPair A P)

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop

private theorem rhs_poly : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop

theorem unitSystem_poly : ComputableInPolyTime (fun p : Axes × Nat => unitSystem p.1 p.2) (encPair A U) G := by
  let input := encPair A U
  let args := fst input U
  let j := snd input U
  have ns := listGetDWithInput args.fst' j []
  have parity := beq j args.snd'
  have rows := unary_range' ((length_list K).comp (fst A U))
  have result := mapWithInput (encIn := input) (encA := U)
    (f := fun (p : Axes × Nat) j => (⟨p.1.getD j [],j == p.2⟩ : Eqn))
    rows (encAffineEquation_mk_polyTime N ns parity)
  exact result.of_enc_eq (fun p => by simp only [unitSystem,List.getD_eq_getElem?_getD]; rfl)

theorem full_poly : ComputableInPolyTime full A B := by
  have choose := unary_range' (length_list K)
  exact allWithInput (test := fun axes i => XORSAT.solve (unitSystem axes i)) choose
    (XORSAT.computableInPolyTime_solve.comp unitSystem_poly)

theorem canonical_poly : ComputableInPolyTime (fun p : Names × Names => canonical p.1 p.2) P K := by
  let q := fst P N
  exact filterWithInput (test := fun (p : Names × Names) v => p.2.contains v)
    (fst K K) (contains q.snd' (snd P N))

theorem add_poly : ComputableInPolyTime (fun p : Names × Chart => add p.1 p.2.1 p.2.2) (encPair K P) K :=
  canonical_poly.comp ((fst K P).prod (ParityElimination.supportXor_poly.comp (snd K P)))

theorem active_poly : ComputableInPolyTime active D D :=
  filter XORSAT.computableInPolyTime_solve

theorem vocabulary_poly : ComputableInPolyTime vocabulary D K :=
  (AutarkyProfile.dedup_poly N).comp ((flatten N).comp (map AffineRows.labels_poly))

theorem profile_poly : ComputableInPolyTime (fun p : Names × Equations => profile p.1 p.2) Front A := by
  let job := fst Front E
  let e := snd Front E
  have canon := canonical_poly.comp (job.fst'.prod (vars_poly.comp e))
  have xs := mapWithInput (encIn := Front) (encA := E)
    (f := fun (p : Names × Equations) (e : Eqn) => canonical p.1 e.vars) (snd K G) canon
  let nonzero := filter (bool_not.comp (listIsEmpty' N))
  exact (AutarkyProfile.dedup_poly K).comp (nonzero.comp xs)

attribute [local irreducible] profile add in
theorem plane_poly : ComputableInPolyTime (fun p : Names × Equations => plane p.1 p.2) Front A := by
  let x := listGetDWithInput (snd K A) (const 0) []
  let y := listGetDWithInput (snd K A) (const 1) []
  have third := add_poly.comp ((fst K A).prod (x.prod y))
  have words := cons' x (cons' y (cons' third (const [])))
  have enough := unary_le' (const 2) ((length_list K).comp (snd K A))
  have step : ComputableInPolyTime (fun p : Names × Axes =>
      match p.2 with | x::y::_ => [x,y,add p.1 x y] | _ => []) Layout A :=
    (enough.ite words (const [])).of_enc_eq (fun p => by
      rcases p with ⟨ns,_|⟨x,_|⟨y,rest⟩⟩⟩ <;> rfl)
  exact step.comp ((fst K G).prod profile_poly)

theorem samePlane_poly : ComputableInPolyTime (fun p : Axes × Axes => samePlane p.1 p.2) (encPair A A) B := by
  let input := encPair A A
  let p := fst input K
  let x := snd input K
  have left := allWithInput (test := fun (p : Axes × Axes) x => p.2.contains x) (fst A A) (contains p.snd' x)
  have right := allWithInput (test := fun (p : Axes × Axes) x => p.1.contains x) (snd A A) (contains p.fst' x)
  exact bool_and' left right

theorem representative_poly : ComputableInPolyTime (fun p : List Axes × Axes => representative p.1 p.2)
    (encPair (encList A) A) A := by
  let input := encPair (encList A) A
  let p := fst input A
  have found := findWithInput (test := fun (p : List Axes × Axes) q => samePlane p.2 q)
    (fst (encList A) A) (samePlane_poly.comp (p.snd'.prod (snd input A)))
  exact (optionGetDWithInput found (snd (encList A) A)).of_enc_eq (fun p => by
    simp only [representative])

theorem sharedIn_poly : ComputableInPolyTime (fun p : List Axes × Axes => sharedIn p.1 p.2)
    (encPair (encList A) A) A := by
  let input := encPair (encList A) A
  let selected := encPair input K
  let q := snd selected A
  let item := fst selected A
  have diff := bool_not.comp (samePlane_poly.comp (item.fst'.snd'.prod q))
  have someOther := anyWithInput (test := fun (p : (List Axes × Axes) × Names) q =>
    !samePlane p.1.2 q && q.contains p.2) (fst input K).fst' (bool_and' diff (contains q item.snd'))
  exact filterWithInput (test := fun (p : List Axes × Axes) s => p.1.any fun q =>
    !samePlane p.2 q && q.contains s) (snd (encList A) A) someOther

attribute [local irreducible] sharedIn in
theorem localAxes_poly : ComputableInPolyTime (fun p : List Axes × Axes => localAxes p.1 p.2)
    (encPair (encList A) A) A := by
  let input := encPair A A
  let x := fst A A
  let y := snd A A
  have available := filterWithInput (test := fun (p : Axes × Axes) v => !p.1.contains v) y
    (bool_not.comp (contains (fst input K).fst' (snd input K)))
  have need := unary_sub' (const 2) ((length_list K).comp x)
  have choose := listAppend' x (listTakeWithInput available need)
  exact choose.comp (sharedIn_poly.prod (snd (encList A) A))

theorem charts_poly : ComputableInPolyTime charts A (encList P) := by
  have names := cons' (const (encOut := K) []) (id' (encIn := A))
  let a := fst A K
  let y := snd (encPair A K) K
  let x := (fst (encPair A K) K).snd'
  have pair := mapWithInput (f := fun (p : Axes × Names) y => (p.2,y)) a (x.prod y)
  have product := mapWithInput (f := fun (xs : Axes) x => xs.map fun y => (x,y)) id' pair
  exact ((flatten P).comp product).comp names

theorem code_poly : ComputableInPolyTime (fun p : (Names × Chart) × Names => code p.1.1 p.1.2 p.2)
    (encPair (encPair K P) K) (encOption M) := by
  let p := fst (encPair K P) K
  let t := canonical_poly.comp (p.fst'.prod (snd (encPair K P) K))
  let chart := p.snd'
  have third := add_poly.comp p
  exact ((listIsEmpty' N).comp t).ite (const (some (false,false)))
    ((beq t chart.fst').ite (const (some (true,false)))
      ((beq t chart.snd').ite (const (some (false,true)))
        ((beq t third).ite (const (some (true,true))) (const none))))

theorem covers_poly : ComputableInPolyTime (fun p : (Names × Equations) × Chart => covers p.1.1 p.1.2 p.2)
    (encPair Front P) B := by
  let input := encPair Front P
  let p := fst input E
  let e := snd input E
  have choice := code_poly.comp ((p.fst'.fst'.prod p.snd').prod (vars_poly.comp e))
  exact allWithInput (test := fun (p : (Names × Equations) × Chart) (e : Eqn) =>
    (code p.1.1 p.2 e.vars).isSome) (fst Front P).snd' ((optionIsSome (id' (encIn := encOption M))).comp choice)

theorem chartFor_poly : ComputableInPolyTime (fun p : Names × (Axes × Equations) => chartFor p.1 p.2.1 p.2.2)
    Search (encOption P) := by
  let q := fst Search P
  have options := charts_poly.comp (snd K (encPair A G)).fst'
  exact findWithInput (test := fun (p : Names × (Axes × Equations)) c => covers p.1 p.2.2 c)
    options (covers_poly.comp ((q.fst'.prod q.snd'.snd').prod (snd Search P)))

attribute [local irreducible] profile chartFor in
theorem extra_poly : ComputableInPolyTime (fun p : Names × (Axes × Equations) => extra p.1 p.2.1 p.2.2)
    Search A := by
  let p := snd K (encPair A G)
  have pr := profile_poly.comp ((fst K (encPair A G)).prod p.snd')
  have singleton := beq ((length_list K).comp pr) (const 1)
  have missing := bool_not.comp (optionIsSome chartFor_poly)
  exact ((bool_and' singleton missing).ite pr (const [])).of_enc_eq (fun q => by
    unfold extra
    simp only [Function.comp_apply]
    rcases profile q.1 q.2.2 with _|⟨x,_|⟨y,rest⟩⟩
    · rfl
    · cases (chartFor q.1 q.2.1 q.2.2).isSome <;> rfl
    · rfl)

attribute [local irreducible] plane localAxes extra representative in
theorem dictionary_poly : ComputableInPolyTime (fun p : Names × Denials => dictionary p.1 p.2) (encPair K D) A := by
  let input := encPair K D
  let q := fst input G
  let r := snd input G
  have ps := mapWithInput (f := fun (p : Names × Denials) r => plane p.1 r) (snd K D)
    (plane_poly.comp (q.fst'.prod r))
  let pl := encList A
  have chosen := mapWithInput (f := fun (ps : List Axes) p => localAxes ps (representative ps p))
    (id' (encIn := pl)) (localAxes_poly.comp ((fst pl A).prod representative_poly))
  have common := (AutarkyProfile.dedup_poly K).comp ((flatten K).comp (chosen.comp ps))
  let pkg := encPair K (encPair A D)
  let j := fst pkg G
  have checks := mapWithInput (f := fun (p : Names × (Axes × Denials)) r => extra p.1 p.2.1 r)
    (snd K (encPair A D)).snd'
    (extra_poly.comp (j.fst'.prod (j.snd'.fst'.prod (snd pkg G))))
  have both := listAppend' (snd K (encPair A D)).fst' ((flatten K).comp checks)
  exact ((AutarkyProfile.dedup_poly K).comp both).comp ((fst K D).prod (common.prod (snd K D)))

theorem prepare_poly : ComputableInPolyTime prepare D H := by
  let names := vocabulary_poly
  have stage := names.prod ((dictionary_poly.comp (names.prod (id' (encIn := D)))).prod id')
  exact stage.comp active_poly

private theorem idx_agrees (xs : Axes) (s : Names) :
    @List.idxOf Names instBEqOfDecidableEq s xs = xs.idxOf s := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.idxOf_cons,beq_iff_eq,ih]

theorem chartVars_poly : ComputableInPolyTime (fun p : (Axes × Chart) × (Bool × Bool) =>
    chartVars p.1.1 p.1.2 p.2) (encPair (encPair A P) M) K := by
  let p := fst (encPair A P) M
  let bits := snd (encPair A P) M
  have one (left : Bool) : ComputableInPolyTime (fun p : (Axes × Chart) × (Bool × Bool) =>
      let s := if left then p.1.2.1 else p.1.2.2
      if (if left then p.2.1 else p.2.2) && !s.isEmpty then [p.1.1.idxOf s] else [])
      (encPair (encPair A P) M) K := by
    cases left
    · let s := p.snd'.snd'
      have i := unary_to_binary.comp (idxOfWithInput p.fst' s)
      exact ((bool_and' bits.snd' (bool_not.comp ((listIsEmpty' N).comp s))).ite
        (cons' i (const [])) (const [])).of_enc_eq (fun _ => by simp [Function.comp_apply,idx_agrees])
    · let s := p.snd'.fst'
      have i := unary_to_binary.comp (idxOfWithInput p.fst' s)
      exact ((bool_and' bits.fst' (bool_not.comp ((listIsEmpty' N).comp s))).ite
        (cons' i (const [])) (const [])).of_enc_eq (fun _ => by simp [Function.comp_apply,idx_agrees])
  exact listAppend' (one true) (one false)

theorem rewriteRow_poly : ComputableInPolyTime (fun p : (Names × (Axes × Chart)) × Eqn =>
    rewriteRow p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair Params E) E := by
  let p := fst Params E
  let e := snd Params E
  have encoded := code_poly.comp ((p.fst'.prod p.snd'.snd').prod (vars_poly.comp e))
  have mask := optionGetDWithInput encoded (const (false,false))
  exact encAffineEquation_mk_polyTime N (chartVars_poly.comp (p.snd'.prod mask)) (rhs_poly.comp e)

attribute [local irreducible] chartFor rewriteRow SeedBinary.encode in
theorem emit_poly : ComputableInPolyTime (fun p : Names × (Axes × Equations) => emit p.1 p.2.1 p.2.2)
    Search F := by
  let input := encPair Search P
  let p := fst Search P
  let c := snd Search P
  let body := fst input E
  have job := body.fst'.fst'.prod (body.fst'.snd'.fst'.prod body.snd')
  have translated := mapWithInput
    (f := fun (q : (Names × (Axes × Equations)) × Chart) e => rewriteRow q.1.1 q.1.2.1 q.2 e)
    p.snd'.snd' (rewriteRow_poly.comp (job.prod (snd input E)))
  have result := optionElimWithInput
    (body := fun (q : Names × (Axes × Equations)) c => SeedBinary.encode (q.2.2.map (rewriteRow q.1 q.2.1 c)))
    chartFor_poly (const none) (SeedBinary.encode_poly.comp translated)
  exact result.of_enc_eq (fun q => by unfold emit; cases chartFor q.1 q.2.1 q.2.2 <;> rfl)

theorem axesValid_poly : ComputableInPolyTime (fun p : Names × Axes => axesValid p.1 p.2) Layout B := by
  let p := fst Layout K
  let s := snd Layout K
  have canon := canonical_poly.comp (p.fst'.prod s)
  exact allWithInput (test := fun (p : Names × Axes) s => canonical p.1 s == s) (snd K A) (beq canon s)

attribute [local irreducible] full emit SeedBinary.gather in
theorem decidePlan_poly : ComputableInPolyTime decidePlan H F := by
  let p := fst H G
  let context := snd K (encPair A D)
  have valid := axesValid_poly.comp ((fst K (encPair A D)).prod context.fst')
  have check := full_poly.comp context.fst'
  have outs := mapWithInput (f := fun (p : Plan) r => emit p.1 p.2.1 r) context.snd'
    (emit_poly.comp (p.fst'.prod (p.snd'.fst'.prod (snd H G))))
  exact (bool_and' valid check).ite (SeedBinary.gather_poly.comp outs) (const none)

theorem translate_poly : ComputableInPolyTime translate D F := decidePlan_poly.comp prepare_poly

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev St := encPair N XORSAT.Dense.encRow
private abbrev Data := encPair K (encList St)

theorem denials_poly : ComputableInPolyTime (fun p : CNF Nat × SeedBinary.Catalog => denials p.1 p.2)
    (encPair C Data) D := by
  let query := encPair C Data
  let inner := encPair Data R
  have clause := mapWithInput (encIn := inner) (encA := L)
    (f := fun (p : SeedBinary.Catalog × Row) l => SeedBinary.read p.1 l) (snd Data R)
    (SeedBinary.read_poly.comp ((fst inner L).fst'.prod (snd inner L)))
  exact mapWithInput (encIn := query) (encA := R)
    (f := fun (p : CNF Nat × SeedBinary.Catalog) r => r.map (SeedBinary.read p.2)) (fst C Data)
    (clause.comp ((fst query R).snd'.prod (snd query R)))

attribute [local irreducible] SignedAffineStamps.analyze SeedBinary.extend translate denials in
theorem compile_poly : ComputableInPolyTime compile Q F := by
  let tape := encPair B (encList St)
  let package := encPair C (encPair K tape)
  have evidence := SignedAffineStamps.analyze_poly.comp SeedBinary.extend_poly
  have initial := (snd G C).prod ((AffineRows.labels_poly.comp SeedBinary.extend_poly).prod evidence)
  let p := snd C (encPair K tape)
  have lifted := denials_poly.comp ((fst C (encPair K tape)).prod (p.fst'.prod p.snd'.snd'))
  have step : ComputableInPolyTime
      (fun (p : CNF Nat × (Names × (Bool × SignedAffineStamps.Stamps))) =>
        if p.2.2.1 then translate (denials p.1 (p.2.1,p.2.2.2)) else some [[]]) package F :=
    p.snd'.fst'.ite (translate_poly.comp lifted) (const (some [[]]))
  exact step.comp initial

theorem solve_poly : ComputableInPolyTime solve Q O := by
  have answer := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd Q C))
  exact (optionElimWithInput (body := fun (_ : Query) f => some (TwoSAT.solve f))
    compile_poly SeedBinary.solve_poly answer).of_enc_eq
    (fun q => by unfold solve; cases compile q <;> rfl)

theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have found := beq tryMask_poly (const (some true))
  have unit := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact found.ite ((cons' unit q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PlaneWords
