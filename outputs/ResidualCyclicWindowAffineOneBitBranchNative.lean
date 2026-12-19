import ResidualCyclicWindowAffineOneBitBranchSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.OneBitBranch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)

set_option maxHeartbeats 1230000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev H := encPair K E
private abbrev Z := encPair E (encPair G G)
private abbrev I := encOption Z
private abbrev Chart := encPair K I
private abbrev BookEnc := encList Chart
private abbrev Cell := encPair S K
private abbrev Query := encPair Cell G

attribute [local irreducible] CutStream.cutBoard AffineRelativeBasis.select in
theorem one_poly : ComputableInPolyTime (fun p : Rows × Names => one p.1 p.2)
    (encPair G K) (encOption E) := by
  let cut := AffineRelativeBasis.select_poly.comp (CutStream.cutBoard_poly.prod (fst G K))
  let fits := unary_le' (length_list E) (const (encOut := U) 1)
  let first := (optionSome E).comp (headD (encA := E) (encL := encList E) Pair.pad)
  have accept := fits.ite first (const none)
  exact (accept.comp cut).of_enc_eq (fun _ => by
    simp only [Function.comp_apply,decide_eq_true_eq,one,CutStream.cutRows]
    split <;> rename_i bound <;> simp [bound])

private theorem mask_poly : ComputableInPolyTime (fun p : Eqn × Names => mask p.1 p.2) (encPair E K) K := by
  let arg := encPair E K
  let names := encAffineEquation_vars_polyTime N (fst E K)
  let scope := (fst arg N).snd'
  let v := snd arg N
  exact filterWithInput (test := fun (p : Eqn × Names) v => p.2.contains v) names (contains scope v)

attribute [local irreducible] mask in
theorem pin_poly : ComputableInPolyTime (fun p : (Names × Eqn) × Bool => pin p.1.1 p.1.2 p.2)
    (encPair H B) E := by
  let both := fst H B
  let vars := mask_poly.comp (both.snd'.prod both.fst')
  exact encAffineEquation_mk_polyTime N vars (snd H B)

attribute [local irreducible] pin in
theorem restrictions_poly :
    ComputableInPolyTime (fun p : (Names × Eqn) × (Bool × Bool) => restrictions p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair H (encPair B B)) G := by
  let pair := fst H (encPair B B)
  let flags := snd H (encPair B B)
  let empty := const (encIn := encPair H (encPair B B)) (encOut := G) []
  let entry (b : Bool) := cons' (pin_poly.comp (pair.prod (const (encOut := B) b))) empty
  let x := flags.fst'
  let y := flags.snd'
  let out := x.ite (y.ite empty (entry false)) (y.ite (entry true) (const [⟨[],true⟩]))
  exact out.of_enc_eq (fun p => by rcases p.2 with ⟨_|_,_|_⟩ <;> rfl)

attribute [local irreducible] Marginal.projectTo TwoTerminal.localRows in
theorem blockQuery_poly :
    ComputableInPolyTime (fun p : (State × Names) × Rows => blockQuery p.1.1 p.1.2 p.2) Query S := by
  let base := fst Cell G
  let rs := listAppend' base.fst'.fst' (snd Cell G)
  let g := base.snd'
  let a := Marginal.projectTo_poly.comp (rs.prod g)
  let body := TwoTerminal.localRows_poly.comp (base.fst'.snd'.prod g)
  exact a.prod body

attribute [local irreducible] pin restrictions blockQuery Component.solvePieces in
private theorem reply_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (State × Names) × Eqn =>
      let g := p.1.2
      let e := p.2
      let x := Component.solvePieces cap (blockQuery p.1.1 g [pin g e false])
      let y := Component.solvePieces cap (blockQuery p.1.1 g [pin g e true])
      (e,restrictions g e (x == some true) (y == some true),
         restrictions g e (x != some false) (y != some false))) (encPair Cell E) Z := by
  let input := fst Cell E
  let e := snd Cell E
  let pair := input.snd'.prod e
  let branch (b : Bool) :=
    let r := pin_poly.comp (pair.prod (const (encOut := B) b))
    let q := blockQuery_poly.comp (input.prod (cons' r (const (encOut := G) [])))
    (Component.solvePieces_poly cap).comp q
  let x := branch false
  let y := branch true
  let yes (p : Option Bool) := p == some true
  let no (p : Option Bool) := p != some false
  let flag : ComputableInPolyTime yes O B := ComputableInPolyTime.of_finite _
  let maybe : ComputableInPolyTime no O B := ComputableInPolyTime.of_finite _
  let core := pair.prod (x.prod y)
  let take := fst H (encPair O O)
  let left := (snd H (encPair O O)).fst'
  let right := (snd H (encPair O O)).snd'
  let lo := restrictions_poly.comp (take.prod ((flag.comp left).prod (flag.comp right)))
  let hi := restrictions_poly.comp (take.prod ((maybe.comp left).prod (maybe.comp right)))
  exact e.prod ((lo.prod hi).comp core)

attribute [local irreducible] one Component.solvePieces blockQuery restrictions pin in
theorem summary_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × Names => summary cap p.1 p.2) Cell I := by
  let chosen := one_poly.comp ((fst S K).fst'.prod (snd S K))
  exact optionMapWithInput chosen (reply_poly cap)

attribute [local irreducible] summary Marginal.layout in
theorem book_poly (cap : Nat) : ComputableInPolyTime (book cap) S BookEnc :=
  mapWithInput (f := fun (s : State) g => (g,summary cap s g))
    Marginal.layout_poly ((snd S K).prod (summary_poly cap))

theorem chooseCenter_poly : ComputableInPolyTime chooseCenter BookEnc (encOption K) := by
  let z := snd BookEnc Chart
  let empty := bool_not.comp (optionIsSome z.snd')
  let first := findWithInput (test := fun (_ : Book) item => item.2.isNone) id'
    (empty.of_enc_eq (fun p => by
      dsimp only [Function.comp_apply]
      cases p.2.2 <;> rfl))
  have start : ComputableInPolyTime (List.head? (α := Names × Option Summary)) BookEnc (encOption Chart) :=
    (findWithInput (test := fun (_ : Book) _ => true) id' (const true)).of_enc_eq
      (fun p => by cases p <;> rfl)
  let default := optionElimWithInput (body := fun (_ : Book) q => some q)
    first start ((optionSome Chart).comp z)
  let out := optionMapWithInput (f := fun (_ : Book) (p : Names × Option Summary) => p.1)
    default z.fst'
  exact out.of_enc_eq (fun ps => by
    dsimp only [chooseCenter]
    cases ps.find? (fun item => item.2.isNone) <;> rfl)

theorem withoutCenter_poly :
    ComputableInPolyTime (fun p : Book × Names => withoutCenter p.1 p.2) (encPair BookEnc K) BookEnc := by
  let q := fst (encPair BookEnc K) Chart
  let r := snd (encPair BookEnc K) Chart
  let keep := bool_not.comp (beq r.fst' q.snd')
  exact filterWithInput (test := fun (p : Book × Names) (v : Names × Option Summary) => v.1 != p.2)
    (fst BookEnc K) (keep.of_enc_eq (fun _ => rfl))

private theorem extra_poly (upper : Bool) : ComputableInPolyTime (extra upper) BookEnc G := by
  let arg := encPair BookEnc Chart
  let item := (snd BookEnc Chart).snd'
  let rows := (snd arg Z).snd'
  have choose : ComputableInPolyTime
      (fun p : (Book × (Names × Option Summary)) × Summary =>
        if upper then p.2.2.2 else p.2.2.1) (encPair arg Z) G := by
    cases upper
    · exact rows.fst'
    · exact rows.snd'
  let query := optionElimWithInput (body := fun (_ : Book × (Names × Option Summary)) p =>
    if upper then p.2.2 else p.2.1) item (const (encOut := G) []) choose
  have oneItem : ComputableInPolyTime
      (fun p : Book × (Names × Option Summary) => rowsFor upper p.2.2) arg G :=
    query.of_enc_eq (fun p => by cases p.2.2 <;> rfl)
  exact flatMapWithInput (f := fun (_ : Book) item => rowsFor upper item.2) id' oneItem

private theorem verdict_poly : ComputableInPolyTime (fun p : Option Bool × Option Bool => verdict p.1 p.2)
    (encPair O O) O := ComputableInPolyTime.of_finite _

attribute [local irreducible] verdict extra blockQuery Component.solvePieces in
theorem runCenter_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (State × Names) × Book => runCenter cap p.1.1 p.1.2 p.2)
      (encPair Cell BookEnc) O := by
  let ps := snd Cell BookEnc
  let check := optionIsSome (snd (encPair Cell BookEnc) Chart).snd'
  let good := allWithInput (test := fun (_ : (State × Names) × Book) item => item.2.isSome) ps check
  let query (upper : Bool) := blockQuery_poly.comp ((fst Cell BookEnc).prod ((extra_poly upper).comp ps))
  let ask (upper : Bool) := (Component.solvePieces_poly cap).comp (query upper)
  exact good.ite (verdict_poly.comp ((ask false).prod (ask true))) (const none)

attribute [local irreducible] CutStream.rejects book chooseCenter withoutCenter runCenter in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let arg := encPair S BookEnc
  let codes := (snd S BookEnc)
  let chosen := chooseCenter_poly.comp codes
  let outer := fst arg K
  let center := snd arg K
  let leaves := withoutCenter_poly.comp (outer.snd'.prod center)
  let result := (runCenter_poly cap).comp ((outer.fst'.prod center).prod leaves)
  let core := optionElimWithInput (body := fun (p : State × Book) g =>
    runCenter cap p.1 g (withoutCenter p.2 g)) chosen (const (encOut := O) none) result
  let out := CutStream.rejects_poly.ite (const (some false)) (core.comp ((id' (encIn := S)).prod (book_poly cap)))
  exact out.of_enc_eq (fun s => by
    dsimp only [solveResidual,Function.comp_apply]
    cases CutStream.rejects s <;> cases chooseCenter (book cap s) <;> rfl)

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

private theorem merge_poly : ComputableInPolyTime merge (encPair O O) O :=
  ComputableInPolyTime.of_finite _

private theorem header_poly : ComputableInPolyTime Boundary.header S U :=
  unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)

attribute [local irreducible] recognized Boundary.header branch merge in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  let n := fst U G
  let rows := snd U G
  let scan (phase : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) phase)).prod rows)
  let execute := merge_poly.comp ((scan false).prod (scan true))
  exact recognized_poly.ite (execute.comp (header_poly.prod (fst G F))) (const none)

attribute [local irreducible] attempt Seam.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (Seam.solveMixed_poly cap)

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms one_poly
#print axioms blockQuery_poly
#print axioms summary_poly
#print axioms book_poly
#print axioms chooseCenter_poly
#print axioms withoutCenter_poly
#print axioms runCenter_poly
#print axioms solveResidual_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.OneBitBranch
