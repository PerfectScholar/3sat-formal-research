import ResidualNAEQuadraticTwoSumChainEntry
import ResidualNAEQuadraticTwoSumChainProfileNative
import ResidualNAEQuadraticTwoSumMatchBlocksNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)

set_option maxHeartbeats 810000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev E := encPair K K
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encPair W L
private abbrev D := encPair C Ks
private abbrev F := encPair K Ks
private abbrev Fs := encList F
private abbrev Source := (List Coupling × Layout) × List Key
private abbrev Q := encPair D I
private abbrev Result := encOption B

private theorem tails_poly : ComputableInPolyTime (tails (α := Key)) Ks Fs := by
  let J := encPair K U
  let src := fst Ks J
  let row := snd Ks J
  let later := listDropWithInput src (unary_add' row.snd' (const 1))
  exact mapWithInput (f := fun (xs : List Key) p => (p.1,xs.drop (p.2+1)))
    (zipIdx K) (row.fst'.prod later)

private theorem rate_poly : ComputableInPolyTime (fun p : Layout × (Key × Key) =>
    rate p.1 p.2.1 p.2.2) (encPair L E) I := by
  let d := fst L E
  let q := snd L E
  let hitP := contains d.fst' q.fst'
  let hitQ := contains d.fst' q.snd'
  let cs := d.snd'
  exact hitP.ite (hitQ.ite cs.fst' cs.snd'.snd') (hitQ.ite cs.snd'.snd' cs.snd'.fst')

private theorem correction_poly : ComputableInPolyTime
    (fun p : (List Coupling × Layout) × (Key × Key) => edgeCorrection p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair C E) I := by
  let es := (fst C E).fst'
  let l := (fst C E).snd'
  let pq := snd C E
  let weight := Match.bias_read_poly.comp (es.prod pq)
  let baseline := rate_poly.comp (l.prod pq)
  exact intBin_mul' (const 2) (intBin_sub' weight baseline)

private abbrev A := (List Coupling × Layout) × (Key × List Key)
private abbrev SiteInput := encPair C F

private theorem next_edge_poly : ComputableInPolyTime (fun p : A =>
    p.2.2.head?.elim 0 (edgeCorrection p.1.1 p.1.2 p.2.1)) SiteInput I := by
  let row := snd C F
  let first := listHeadDWithInput row.snd' row.fst'
  let nonempty := unary_lt' (const 0) ((length_list K).comp row.snd')
  have args : ComputableInPolyTime (fun p : A =>
    (p.1,(p.2.1,p.2.2.headD p.2.1))) SiteInput (encPair C E) :=
    (fst C F).prod (row.fst'.prod first)
  have value := ComputableInPolyTime.comp (encMid := encPair C E) correction_poly args
  refine (nonempty.ite value (const 0)).of_enc_eq ?_
  rintro ⟨⟨es,l⟩,p,qs⟩
  apply congrArg I
  cases qs <;> simp

private theorem local_price_poly : ComputableInPolyTime (fun p : A =>
    penalty p.1.1 p.2.1-rate p.1.2 p.2.1 p.2.1) SiteInput I := by
  let data := fst C F
  let p := (snd C F).fst'
  let unary := intBin_mul' (const (-2)) (lock_poly.comp (data.fst'.prod p))
  let prior := rate_poly.comp (data.snd'.prod (p.prod p))
  exact (intBin_sub' unary prior).of_enc_eq (fun _ => rfl)

private theorem site_poly : ComputableInPolyTime (fun p : A =>
    site p.1.1 p.1.2 p.2.1 p.2.2) SiteInput siteCode := by
  let left := (fst C F).snd'.fst'
  let p := (snd C F).fst'
  exact ((contains left p).prod (local_price_poly.prod next_edge_poly)).of_enc_eq (fun _ => rfl)

private theorem sites_poly : ComputableInPolyTime (fun p : Source => sites p.1.1 p.1.2 p.2) D sitesCode := by
  let build := site_poly.comp ((fst D F).fst'.prod (snd D F))
  exact mapWithInput (f := fun (p : Source) (k : Key × List Key) => site p.1.1 p.1.2 k.1 k.2)
    (tails_poly.comp (snd C Ks)) build

theorem path_fit_poly : ComputableInPolyTime (fun p : Source => pathFit p.1.1 p.1.2 p.2) D B := by
  let T := encPair D F
  let frame := fst T K
  let row := frame.snd'
  let env := frame.fst'.fst'
  let p := row.fst'
  let q := snd T K
  let e := p.prod q
  let actual := Match.bias_read_poly.comp (env.fst'.prod e)
  let expected := rate_poly.comp (env.snd'.prod e)
  let remainder := listDropWithInput (snd D F).snd' (const 1)
  let yes := allWithInput (test := fun (p : Source × (Key × List Key)) (q : Key) =>
    bias p.1.1.1 p.2.1 q == rate p.1.1.2 p.2.1 q) remainder (beq actual expected)
  exact allWithInput (test := fun (p : Source) (k : Key × List Key) =>
    (k.2.drop 1).all fun q => bias p.1.1 k.1 q == rate p.1.2 k.1 q)
    (tails_poly.comp (snd C Ks)) yes

theorem compiled_poly : ComputableInPolyTime (fun p : Source => compiled p.1.1 p.1.2 p.2) D profileCode := by
  let width := (length_list K).comp (snd C Ks)
  let keys := indexing_poly.comp width
  have req : ComputableInPolyTime (fun p : Source => ((indexing p.2.length,sites p.1.1 p.1.2 p.2),(0 : Spin)))
      D batchCode := (keys.prod sites_poly).prod (const (encOut := spinCode) 0)
  exact (ComputableInPolyTime.comp (encMid := batchCode) table_poly req).of_enc_eq (fun _ => rfl)

private theorem core_poly : ComputableInPolyTime (fun p : Layout × Coord => core p.1 p.2)
    (encPair L encCoord) I := by
  let r := (fst L encCoord).snd'
  let p := snd L encCoord
  let x := p.fst'
  let y := p.snd'
  let ax := intBin_mul' (intBin_mul' r.fst' x) x
  let by' := intBin_mul' (intBin_mul' r.snd'.fst' y) y
  let xy := intBin_add' (intBin_mul' x y) (intBin_mul' y x)
  exact intBin_add' (intBin_add' ax by') (intBin_mul' r.snd'.snd' xy)

theorem reaches_poly : ComputableInPolyTime
    (fun p : Source × Int => reaches p.1.1.1 p.1.1.2 p.1.2 p.2) Q B := by
  let V := encPair Q cellCode
  let env := fst V I
  let l := (fst Q cellCode).fst'.fst'.snd'
  let coords := (snd Q cellCode).fst'.fst'
  let core := core_poly.comp (l.prod coords)
  let sum := intBin_add' (core.comp env) (snd V I)
  let test := intBin_le' sum env.fst'.snd'
  let accept := optionElimWithInput (body := fun (p : (Source × Int) × (State × Option Int)) (cost : Int) =>
    decide (TwoSum.core p.1.1.1.2 p.2.1.1+cost ≤ p.1.2)) (snd Q cellCode).snd' (const false) test
  exact anyWithInput (test := fun (p : Source × Int) (row : State × Option Int) =>
    row.2.elim false (fun cost => decide (TwoSum.core p.1.1.2 row.1.1+cost ≤ p.2)))
    (compiled_poly.comp (fst D I)) accept

theorem decide_path_poly : ComputableInPolyTime
    (fun p : Source × Int => decidePath p.1.1.1 p.1.1.2 p.1.2 p.2) Q Result :=
  (path_fit_poly.comp (fst D I)).ite ((optionSome B).comp reaches_poly) (const none)

private theorem distinct_poly : ComputableInPolyTime allDistinct Ks B := by
  let e := snd Ks E
  exact allWithInput (test := fun (_ : List Key) (p : Key × Key) => p.1 != p.2)
    (pairs_poly K) (bool_not.comp (beq e.fst' e.snd'))

private theorem order_check_poly : ComputableInPolyTime (fun p : List Key × List Key => orderCheck p.1 p.2)
    (encPair Ks Ks) B := by
  let J := encPair Ks Ks
  let env := fst J K
  let p := snd J K
  let checkL := allWithInput (test := fun (p : List Key × List Key) q => p.2.contains q)
    (fst Ks Ks) (contains env.snd' p)
  let checkR := allWithInput (test := fun (p : List Key × List Key) q => p.1.contains q)
    (snd Ks Ks) (contains env.fst' p)
  exact bool_and' (distinct_poly.comp (snd Ks Ks)) (bool_and' checkL checkR)

private abbrev Order := ((List Coupling × Layout) × (List Key × List Key)) × Int
private abbrev OrderCode := encPair (encPair C (encPair Ks Ks)) I

theorem decide_ordered_poly : ComputableInPolyTime (fun p : Order =>
    decideOrdered p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) OrderCode Result := by
  let cfg := fst (encPair C (encPair Ks Ks)) I
  let time := snd (encPair C (encPair Ks Ks)) I
  let symmetric := RootDebit.symmetric_bias_poly.comp (cfg.fst'.fst'.prod cfg.snd'.fst')
  let order := order_check_poly.comp cfg.snd'
  have req : ComputableInPolyTime (fun p : Order => ((p.1.1,p.1.2.2),p.2)) OrderCode Q :=
    (cfg.fst'.prod cfg.snd'.snd').prod time
  exact (bool_and' symmetric order).ite (decide_path_poly.comp req) (const none)

#print axioms path_fit_poly
#print axioms compiled_poly
#print axioms decide_ordered_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
