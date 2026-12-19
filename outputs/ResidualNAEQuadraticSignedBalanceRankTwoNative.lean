import ResidualNAEQuadraticSignedBalanceRankTwo

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.RankTwo

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev Ns := encList N
private abbrev C := encPair R N
private abbrev Cs := encList C
private abbrev CC := encPair C C
private abbrev O := encOption RS

theorem scope_poly : ComputableInPolyTime scope RS Ns := by
  let ns := flatMapWithInput (f:=fun (_ : Balances) r=>r.map Prod.fst)
    (id' (encIn:=RS)) ((map (fst N B)).comp (snd RS R))
  exact (AutarkyProfile.dedup_poly N).comp ns

theorem cells_poly : ComputableInPolyTime cells RS Cs := by
  let J := encPair RS Ns
  let r := snd J R
  let ns := (fst J R).snd'
  let inner := mapWithInput (f:=fun (p : List Nat×Vertices) n=>(p.2,n))
    (fst Ns R) ((fst (encPair Ns R) N).snd'.prod (snd (encPair Ns R) N))
  let body := inner.comp (ns.prod r)
  exact (flatMapWithInput (f:=fun (p : Balances×List Nat) r=>p.2.map (r,·))
    (fst RS Ns) body).comp (id'.prod scope_poly)

theorem coeff_poly : ComputableInPolyTime coeff C I := Gram.coefficient_poly

theorem live_poly : ComputableInPolyTime live C B := bool_not.comp (beq coeff_poly (const 0))

theorem determinant_poly : ComputableInPolyTime (fun p : Cell×Cell=>determinant p.1 p.2) CC I := by
  let p := fst C C
  let q := snd C C
  let a := coeff_poly.comp p
  let d := coeff_poly.comp q
  let b := coeff_poly.comp (p.fst'.prod q.snd')
  let c := coeff_poly.comp (q.fst'.prod p.snd')
  exact intBin_sub' (intBin_mul' a d) (intBin_mul' b c)

theorem independent_poly : ComputableInPolyTime (fun p : Cell×Cell=>independent p.1 p.2) CC B :=
  bool_not.comp (beq determinant_poly (const 0))

theorem left_factor_poly : ComputableInPolyTime (fun p : (Cell×Cell)×Vertices=>leftFactor p.1.1 p.1.2 p.2)
    (encPair CC R) I := by
  let p := (fst CC R).fst'
  let q := (fst CC R).snd'
  let r := snd CC R
  let a := coeff_poly.comp (r.prod p.snd')
  let d := coeff_poly.comp q
  let b := coeff_poly.comp (r.prod q.snd')
  let c := coeff_poly.comp (q.fst'.prod p.snd')
  exact intBin_sub' (intBin_mul' a d) (intBin_mul' b c)

theorem right_factor_poly : ComputableInPolyTime (fun p : (Cell×Cell)×Vertices=>rightFactor p.1.1 p.1.2 p.2)
    (encPair CC R) I := by
  let p := (fst CC R).fst'
  let q := (fst CC R).snd'
  let r := snd CC R
  let a := coeff_poly.comp p
  let d := coeff_poly.comp (r.prod q.snd')
  let b := coeff_poly.comp (p.fst'.prod q.snd')
  let c := coeff_poly.comp (r.prod p.snd')
  exact intBin_sub' (intBin_mul' a d) (intBin_mul' b c)

theorem in_span_poly : ComputableInPolyTime (fun p : (Cell×Cell)×Cell=>inSpan p.1.1 p.1.2 p.2)
    (encPair CC C) B := by
  let p := (fst CC C).fst'
  let q := (fst CC C).snd'
  let t := snd CC C
  let row := (fst CC C).prod t.fst'
  let a := determinant_poly.comp (fst CC C)
  let x := coeff_poly.comp t
  let b := left_factor_poly.comp row
  let y := coeff_poly.comp (p.fst'.prod t.snd')
  let c := right_factor_poly.comp row
  let z := coeff_poly.comp (q.fst'.prod t.snd')
  exact beq (intBin_mul' a x) (intBin_add' (intBin_mul' b y) (intBin_mul' c z))

theorem first_poly : ComputableInPolyTime first Cs (encOption C) :=
  findWithInput (test:=fun (_ : List Cell) p=>live p) id' (live_poly.comp (snd Cs C))

theorem second_poly : ComputableInPolyTime (fun p : List Cell×Cell=>second p.1 p.2)
    (encPair Cs C) (encOption C) :=
  findWithInput (test:=fun (p : List Cell×Cell) q=>independent p.2 q) (fst Cs C)
    (independent_poly.comp ((fst (encPair Cs C) C).snd'.prod (snd (encPair Cs C) C)))

attribute [local irreducible] inSpan second in
theorem second_phase_poly : ComputableInPolyTime (fun p : List Cell×Cell=>
    match second p.1 p.2 with
    | none => some [p.2.1]
    | some q => if p.1.all (inSpan p.2 q) then some [p.2.1,q.1] else none) (encPair Cs C) O := by
  let J := encPair Cs C
  let ctx := fst J C
  let p := ctx.snd'
  let q := snd J C
  let K := encPair J C
  let pair := p.prod q
  let span := allWithInput (test:=fun (r : (List Cell×Cell)×Cell) t=>inSpan r.1.2 r.2 t)
    ctx.fst' (in_span_poly.comp ((pair.comp (fst K C)).prod (snd K C)))
  let two := (optionSome RS).comp (cons' p.fst' (cons' q.fst' (const [])))
  let one := (optionSome RS).comp (cons' (snd Cs C).fst' (const []))
  refine (optionElimWithInput (body:=fun (p : List Cell×Cell) q=>
    if p.1.all (inSpan p.2 q) then some [p.2.1,q.1] else none) second_poly one
    (span.ite two (const none))).of_enc_eq ?_
  intro p
  cases second p.1 p.2 <;> simp

attribute [local irreducible] second in
theorem scan_poly : ComputableInPolyTime scan Cs O := by
  refine (optionElimWithInput (body:=fun (cs : List Cell) p=>
    match second cs p with
    | none => some [p.1]
    | some q => if cs.all (inSpan p q) then some [p.1,q.1] else none) first_poly (const (encOut:=O) (some [])) second_phase_poly).of_enc_eq ?_
  intro cs
  cases h : first cs with
  | none => simp [scan,h]
  | some p =>
    simp only [scan,h,Option.elim]
    cases second cs p <;> rfl

theorem all_even_poly : ComputableInPolyTime allEven RS B := by
  have row : ComputableInPolyTime (fun r : Vertices=>decide (r.length%2=0)) R B := by
    refine (beq (binary_mod' (length_list_binary L) (const 2)) (const 0)).of_enc_eq ?_
    intro r
    by_cases h : r.length%2=0 <;> simp [h]
  exact allWithInput (test:=fun (_ : Balances) r=>decide (r.length%2=0)) id' (row.comp (snd RS R))

attribute [local irreducible] scan cells in
theorem reduce_poly : ComputableInPolyTime reduce RS O :=
  all_even_poly.ite (scan_poly.comp cells_poly) (const none)

theorem solve_small_poly : ComputableInPolyTime solveSmall RS B := by
  let tail := listTail R
  let r := listHeadDWithInput (id' (encIn:=RS)) (const (encOut:=R) [])
  let s := listHeadDWithInput tail (const (encOut:=R) [])
  refine ((listIsEmpty' R).ite (const true)
    (((listIsEmpty' R).comp tail).ite (Reach.decide_row_poly.comp r)
      (JointReach.decide_joint_poly.comp (r.prod s)))).of_enc_eq ?_
  intro rs
  cases rs with
  | nil => rfl
  | cons r rs => cases rs <;> rfl

theorem solve_poly : ComputableInPolyTime solve RS (encOption B) :=
  optionMapWithInput (f:=fun (_ : Balances) out=>solveSmall out) reduce_poly
    (solve_small_poly.comp (snd RS RS))

#print axioms cells_poly
#print axioms in_span_poly
#print axioms reduce_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.RankTwo
