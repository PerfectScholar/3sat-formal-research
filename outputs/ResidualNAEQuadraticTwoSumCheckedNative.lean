import ResidualNAEQuadraticTwoSumChecked
import ResidualNAEQuadraticTwoSumProfileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)

set_option maxHeartbeats 650000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev W := encList encCoupling
private abbrev R := encPair I (encPair I I)
private abbrev La := encPair Ks R
private abbrev C := encPair W La
private abbrev B := encPair K (encOption K)
private abbrev Bs := encList B
private abbrev S := ExceptionSet.Joint.encSpin
private abbrev Job := List Coupling × Layout
private abbrev Piece := (Job × Block) × Spin
private abbrev P := encPair (encPair C B) S
private abbrev Cost := Job × (Key × Int)
private abbrev G := encPair C (encPair K I)
private abbrev Input := (List Coupling × Layout) × List Block
private abbrev In := encPair C Bs

private theorem keys_poly : ComputableInPolyTime keys B Ks := by
  let p := fst K (encOption K)
  let q := snd K (encOption K)
  let yes := cons' (snd B K) (const [])
  let second := optionElimWithInput (body := fun (_ : Block) q => [q]) q (const []) yes
  exact (cons' p second).of_enc_eq (fun ⟨_,q⟩ => by cases q <;> rfl)

private theorem bias_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    bias p.1 p.2.1 p.2.2) (encPair W (encPair K K)) I :=
  intBin_sub' parallel_poly crossed_poly

private theorem rate_poly : ComputableInPolyTime (fun p : Layout × (Key × Key) =>
    rate p.1 p.2.1 p.2.2) (encPair La (encPair K K)) I := by
  let d := fst La (encPair K K)
  let e := snd La (encPair K K)
  let memberP := contains d.fst' e.fst'
  let memberQ := contains d.fst' e.snd'
  exact memberP.ite (memberQ.ite d.snd'.fst' d.snd'.snd'.snd')
    (memberQ.ite d.snd'.snd'.snd' d.snd'.snd'.fst')

private theorem compare_poly : ComputableInPolyTime (fun p : Job × (Key × Key) =>
    bias p.1.1 p.2.1 p.2.2 == rate p.1.2 p.2.1 p.2.2) (encPair C (encPair K K)) encBool := by
  let e := fst C (encPair K K)
  let pair := snd C (encPair K K)
  exact beq (bias_poly.comp (e.fst'.prod pair)) (rate_poly.comp (e.snd'.prod pair))

private theorem agree_poly : ComputableInPolyTime (fun p : Job × (Block × Block) =>
    agree p.1.1 p.1.2 p.2.1 p.2.2) (encPair C (encPair B B)) encBool := by
  let T := encPair C (encPair B B)
  let Q := encPair T K
  let frame := fst Q K
  let args := frame.fst'.fst'.prod (frame.snd'.prod (snd Q K))
  let right := keys_poly.comp (fst T K).snd'.snd'
  let each := allWithInput (test := fun (p : (Job × (Block × Block)) × Key) (q : Key) =>
    bias p.1.1.1 p.2 q == rate p.1.1.2 p.2 q) right (compare_poly.comp args)
  exact allWithInput (test := fun (p : Job × (Block × Block)) (u : Key) =>
    (keys p.2.2).all fun q => bias p.1.1 u q == rate p.1.2 u q)
    (keys_poly.comp (snd C (encPair B B)).fst') each

theorem verify_poly : ComputableInPolyTime (fun p : Input => verify p.1.1 p.1.2 p.2) In encBool := by
  let args := (fst In (encPair B B)).fst'.prod (snd In (encPair B B))
  exact allWithInput (test := fun (p : Input) (bc : Block × Block) => agree p.1.1 p.1.2 bc.1 bc.2)
    ((pairs_poly B).comp (snd C Bs)) (agree_poly.comp args)

private def single (es : List Coupling) (l : Layout) (p : Key) (s : Int) : Offer :=
  (lane l p s,(penalty es p-rate l p p)*s^2)

private def combine (es : List Coupling) (l : Layout) (p q : Key) (x y : Int) : Offer :=
  let a := single es l p x
  let b := single es l q y
  (add a.1 b.1,a.2+b.2+2*(bias es p q-rate l p q)*x*y)

private def direct (es : List Coupling) (l : Layout) (b : Block) (x y : Spin) : Offer :=
  b.2.elim (single es l b.1 (TernaryProfile.signed x)) fun q =>
    combine es l b.1 q (TernaryProfile.signed x) (TernaryProfile.signed (if q = b.1 then x else y))

private theorem direct_eq (es : List Coupling) (l : Layout) (b : Block) (x y : Spin) :
    direct es l b x y = localOffer es l (put b x y) b := by
  obtain ⟨p,q⟩ := b
  cases q with
  | none => simp [direct,single,localOffer,keys,totals,diagonalCost,pairSum,pairs,tails,put]
  | some q =>
    simp [direct,combine,single,localOffer,keys,totals,diagonalCost,pairSum,pairs,tails,put,
      correction,add]

private theorem signed_poly : ComputableInPolyTime TernaryProfile.signed S I := .of_finite _

private theorem single_poly : ComputableInPolyTime (fun p : Cost => single p.1.1 p.1.2 p.2.1 p.2.2)
    G encOffer := by
  let j := fst C (encPair K I)
  let q := snd C (encPair K I)
  let key := q.fst'
  let s := q.snd'
  let w := intBin_mul' (const (-2)) (lock_poly.comp (j.fst'.prod key))
  let r := rate_poly.comp (j.snd'.prod (key.prod key))
  let active := contains j.snd'.fst' key
  let coordinate := active.ite (s.prod (const 0)) ((const 0).prod s)
  let sq := intBin_mul' s s
  exact (coordinate.prod (intBin_mul' (intBin_sub' w r) sq)).of_enc_eq (fun p => by
    apply congrArg encOffer
    simp [single,lane,penalty,pow_two])

private abbrev PairInput := Job × ((Key × Key) × Coord)
private abbrev Link := encPair C (encPair (encPair K K) encCoord)

private theorem combine_poly : ComputableInPolyTime (fun p : PairInput =>
    combine p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) Link encOffer := by
  let r := fst C (encPair (encPair K K) encCoord)
  let opts := snd C (encPair (encPair K K) encCoord)
  let x := opts.snd'.fst'
  let y := opts.snd'.snd'
  let l := single_poly.comp (r.prod (opts.fst'.fst'.prod x))
  let u := single_poly.comp (r.prod (opts.fst'.snd'.prod y))
  let field := intBin_sub' (bias_poly.comp (r.fst'.prod opts.fst'))
    (rate_poly.comp (r.snd'.prod opts.fst'))
  let corr := intBin_mul' (intBin_mul' (intBin_mul' (const 2) field) x) y
  let dx := intBin_add' l.fst'.fst' u.fst'.fst'
  let dy := intBin_add' l.fst'.snd' u.fst'.snd'
  exact (dx.prod dy).prod (intBin_add' (intBin_add' l.snd' u.snd') corr)

private theorem direct_poly : ComputableInPolyTime (fun p : Piece × Spin =>
    direct p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encPair P S) encOffer := by
  let D := encPair P S
  let base := fst P S
  let p := base.fst'.snd'.fst'
  let x := signed_poly.comp base.snd'
  let alone := single_poly.comp (base.fst'.fst'.prod (p.prod x))
  let env := fst D K
  let q := snd D K
  let name := p.comp env
  let equal := beq q name
  let last := equal.ite env.fst'.snd' env.snd'
  let y := signed_poly.comp last
  let joined := combine_poly.comp ((env.fst'.fst'.fst').prod ((name.prod q).prod ((x.comp env).prod y)))
  refine (optionElimWithInput (body := fun (a : Piece × Spin) (q : Key) =>
    combine a.1.1.1.1 a.1.1.1.2 a.1.1.2.1 q (TernaryProfile.signed a.1.2)
      (TernaryProfile.signed (if q == a.1.1.2.1 then a.1.2 else a.2)))
    base.fst'.snd'.snd' alone joined).of_enc_eq ?_
  intro a
  cases h : a.1.1.2.2 <;> simp [direct,h,beq_iff_eq]

theorem menu_poly : ComputableInPolyTime (fun p : Job × Block => menu p.1.1 p.1.2 p.2)
    (encPair C B) encMenu := by
  let T := encPair C B
  let proj := fst T S
  let real := optionElimWithInput (body := fun (_ : Piece) (_ : Key) => alphabet)
    proj.snd'.snd' (const (encOut := encList S) [0]) (const alphabet)
  have entry := mapWithInput (f := fun (p : Piece) (y : Spin) =>
    direct p.1.1.1 p.1.1.2 p.1.2 p.2 y) real direct_poly
  refine (flatMapWithInput (f := fun (p : Job × Block) (x : Spin) =>
    (p.2.2.elim [0] (fun _ => alphabet)).map (fun y => direct p.1.1 p.1.2 p.2 x y))
    (const (encIn := T) (encOut := encList S) alphabet) entry).of_enc_eq ?_
  intro p
  apply congrArg encMenu
  unfold menu
  cases p.2.2 <;> simp [direct_eq]

theorem compiled_poly : ComputableInPolyTime (fun p : Input => compiled p.1.1 p.1.2 p.2) In encProfile := by
  let bs := snd C Bs
  let width := unary_mul' (const 2) ((length_list B).comp bs)
  let menus := mapWithInput (f := fun (p : Input) (b : Block) => menu p.1.1 p.1.2 b)
    bs (menu_poly.comp ((fst In B).fst'.prod (snd In B)))
  exact table_poly.comp ((grid_poly.comp width).prod menus)

private theorem core_poly : ComputableInPolyTime (fun p : Layout × Coord => core p.1 p.2)
    (encPair La encCoord) I := by
  let r := (fst La encCoord).snd'
  let p := snd La encCoord
  let x := p.fst'
  let y := p.snd'
  let ax := intBin_mul' (intBin_mul' r.fst' x) x
  let by' := intBin_mul' (intBin_mul' r.snd'.fst' y) y
  let xy := intBin_add' (intBin_mul' x y) (intBin_mul' y x)
  exact intBin_add' (intBin_add' ax by') (intBin_mul' r.snd'.snd' xy)

theorem reaches_poly : ComputableInPolyTime (fun p : Input × Int => reaches p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair In I) encBool := by
  let T := encPair In I
  let V := encPair T encCell
  let env := fst V I
  let a := (fst T encCell).fst'.fst'.snd'
  let cf := core_poly.comp (a.prod (snd T encCell).fst')
  let sum := intBin_add' (cf.comp env) (snd V I)
  let test := intBin_le' sum env.fst'.snd'
  let accept := optionElimWithInput (body := fun (p : (Input × Int) × (Coord × Option Int)) (cost : Int) =>
    decide (core p.1.1.1.2 p.2.1+cost ≤ p.1.2)) (snd T encCell).snd' (const false) test
  exact anyWithInput (test := fun (p : Input × Int) (row : Coord × Option Int) =>
    row.2.elim false (fun cost => decide (core p.1.1.2 row.1+cost ≤ p.2)))
    (compiled_poly.comp (fst In I)) accept

theorem decide_with_poly : ComputableInPolyTime (fun p : Input × Int =>
    decideWith p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair In I) (encOption encBool) :=
  (verify_poly.comp (fst In I)).ite ((optionSome encBool).comp reaches_poly) (const none)

#print axioms verify_poly
#print axioms menu_poly
#print axioms compiled_poly
#print axioms decide_with_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum
