import ResidualNAEQuadraticCliqueSymmetricPairPinnedProfiles
import ResidualNAEQuadraticCliqueSymmetricPairCountNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 395000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev Q := encPair K K
private abbrev Ks := encList K
private abbrev Ws := encList encCoupling
private abbrev L := encList I
private abbrev RatesCode := encPair (encPair I I) (encPair I (encPair I I))
private abbrev M := encPair (encPair Ks Ks) RatesCode
private abbrev C := encPair I I
private abbrev Cs := encList C
private abbrev D := encPair L I
private abbrev UC := encPair U U
private abbrev J := encPair D U
private abbrev A := encPair Ws K
private abbrev Y := (List Coupling × Key) × List Key
private abbrev F := encPair A Ks
private abbrev Args := (List Coupling × Key) × (Model × Int)
private abbrev E := encPair A (encPair M I)

private theorem field_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    field p.1 p.2.1 p.2.2) (encPair Ws Q) I :=
  intBin_mul' (const 2) (intBin_sub' parallel_poly crossed_poly)

private theorem order_poly : ComputableInPolyTime (fun p : Y => order p.1.1 p.1.2 p.2) F Ks := by
  let x := fst (encPair F K) K
  let a := x.snd'
  let b := snd (encPair F K) K
  let args := x.fst'.fst'
  let vA := field_poly.comp (args.fst'.prod (args.snd'.prod a))
  let vB := field_poly.comp (args.fst'.prod (args.snd'.prod b))
  let rel (p : Y) (u v : Key) := field p.1.1 p.1.2 u ≤ field p.1.1 p.1.2 v
  have cmp : ComputableInPolyTime (fun q : (Y × Key) × Key => decide (rel q.1.1 q.1.2 q.2))
      (encPair (encPair F K) K) B := intBin_le' vA vB
  exact (insertionSortWithInput (r := rel) (snd A Ks) cmp).of_enc_eq (fun _ => rfl)

theorem fields_poly : ComputableInPolyTime (fun p : Y => fields p.1.1 p.1.2 p.2) F L := by
  let a := (fst F K).fst'
  let w := field_poly.comp (a.fst'.prod (a.snd'.prod (snd F K)))
  exact mapWithInput (f := fun (p : Y) v => field p.1.1 p.1.2 v) order_poly w

private theorem supports_poly : ComputableInPolyTime (fun p : Nat × Nat => supports p.1 p.2) UC (encList UC) := by
  let n := fst U U
  let j := snd U U
  let p := unary_sub' j n
  let q := unary_sub' n j
  let k := unary_div' (unary_sub' (unary_sub' n p) q) (const 2)
  let choices := unary_range' (unary_add' k (const 1))
  let extra := snd UC U
  let x := unary_add' (p.comp (fst UC U)) extra
  let y := unary_add' (q.comp (fst UC U)) extra
  exact mapWithInput (f := fun (p : Nat × Nat) k => (p.2-p.1+k,p.1-p.2+k)) choices (x.prod y)

private theorem local_price_poly : ComputableInPolyTime (fun p : (List Int × Int) × Counts =>
    localPrice p.1.1 p.1.2 p.2) (encPair D UC) I := by
  let ws := (fst D UC).fst'
  let rate := (fst D UC).snd'
  let p := (snd D UC).fst'
  let q := (snd D UC).snd'
  let start := unary_sub' ((length_list I).comp ws) q
  let ac := intBin_natCast.comp (unary_to_binary.comp (unary_add' p q))
  let lo := intBin_sum.comp (listTakeWithInput ws p)
  let hi := intBin_sum.comp (listDropWithInput ws start)
  refine (intBin_add' (intBin_mul' rate ac) (intBin_sub' lo hi)).of_enc_eq ?_
  intro x
  apply congrArg I
  simp [localPrice,active,extremes,sumOf,Function.comp_apply,Nat.cast_add]

private theorem prices_at_poly : ComputableInPolyTime (fun p : (List Int × Int) × Nat =>
    pricesAt p.1.1 p.1.2 p.2) J L := by
  let source := ((length_list I).comp (fst D U).fst').prod (snd D U)
  let candidates := supports_poly.comp source
  let w := local_price_poly.comp ((fst J UC).fst'.prod (snd J UC))
  exact mapWithInput (f := fun (p : (List Int × Int) × Nat) c => localPrice p.1.1 p.1.2 c)
    candidates w

private theorem least_poly : ComputableInPolyTime least L I := by
  let a := (fst (encPair L I) I).snd'
  let b := snd (encPair L I) I
  have sorted := insertionSortWithInput (r := fun (_ : List Int) x y => x ≤ y)
    (id' (encIn := L)) (intBin_le' a b)
  exact listHeadDWithInput sorted (const 0)

theorem chart_poly : ComputableInPolyTime (fun p : List Int × Int => chart p.1 p.2) D Cs := by
  let cnt := (length_list I).comp (fst L I)
  let js := unary_range' (unary_add' (unary_mul' (const 2) cnt) (const 1))
  let ix := intBin_natCast.comp (unary_to_binary.comp (snd D U))
  let sz := intBin_natCast.comp (unary_to_binary.comp (cnt.comp (fst D U)))
  let row := (intBin_sub' ix sz).prod (least_poly.comp prices_at_poly)
  exact mapWithInput (f := fun (p : List Int × Int) (j : Nat) =>
    ((j : Int)-(p.1.length : Int),least (pricesAt p.1 p.2 j))) js row

private theorem joined_poly : ComputableInPolyTime (fun p : Model × ((Int × Int) × (Int × Int)) =>
    joined p.1 p.2.1 p.2.2) (encPair M (encPair C C)) I := by
  let m := (fst M (encPair C C)).snd'.snd'
  let x := (snd M (encPair C C)).fst'
  let y := (snd M (encPair C C)).snd'
  let a := intBin_mul' m.fst' (intBin_mul' x.fst' x.fst')
  let b := intBin_mul' m.snd'.fst' (intBin_mul' y.fst' y.fst')
  let c := intBin_mul' (intBin_mul' (intBin_mul' (const 2) m.snd'.snd') x.fst') y.fst'
  refine (intBin_add' (intBin_add' (intBin_add' (intBin_add' x.snd' a) y.snd') b) c).of_enc_eq ?_
  intro p
  apply congrArg I
  simp only [joined,pow_two]

private theorem scan_poly : ComputableInPolyTime
    (fun s : (Model × Int) × (Profile × Profile) =>
      s.2.1.any fun x => s.2.2.any fun y => decide (joined s.1.1 x y ≤ s.1.2))
    (encPair (encPair M I) (encPair Cs Cs)) B := by
  let R := encPair (encPair M I) (encPair Cs Cs)
  let ctx := (fst (encPair R C) C).fst'.fst'
  let x := (fst (encPair R C) C).snd'
  let y := snd (encPair R C) C
  let cost := joined_poly.comp (ctx.fst'.prod (x.prod y))
  have inner := anyWithInput (test := fun (s : ((Model × Int) × (Profile × Profile)) × (Int × Int)) y =>
    decide (joined s.1.1.1 s.2 y ≤ s.1.1.2)) (fst R C).snd'.snd' (intBin_le' cost ctx.snd')
  exact anyWithInput (test := fun (s : (Model × Int) × (Profile × Profile)) x =>
    s.2.2.any fun y => decide (joined s.1.1 x y ≤ s.1.2)) (snd (encPair M I) (encPair Cs Cs)).fst' inner

theorem pinned_reaches_poly : ComputableInPolyTime
    (fun p : Args => pinnedReaches p.1.1 p.1.2 p.2.1 p.2.2) E B := by
  let src := fst A (encPair M I)
  let req := snd A (encPair M I)
  let m := req.fst'
  let w := m.snd'
  let l := fields_poly.comp (src.prod m.fst'.fst')
  let r := fields_poly.comp (src.prod m.fst'.snd')
  let dl := intBin_sub' w.fst'.fst' w.snd'.fst'
  let dr := intBin_sub' w.fst'.snd' w.snd'.snd'.fst'
  let a := chart_poly.comp (l.prod dl)
  let b := chart_poly.comp (r.prod dr)
  exact scan_poly.comp (req.prod (a.prod b))

#print axioms fields_poly
#print axioms chart_poly
#print axioms pinned_reaches_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned
