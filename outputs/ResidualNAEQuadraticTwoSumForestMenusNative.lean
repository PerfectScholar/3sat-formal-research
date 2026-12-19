import ResidualNAEQuadraticTwoSumForestMenus

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)

set_option maxHeartbeats 900000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

abbrev rootCode := encPair encMenu (encPair encMenu encMenu)

private abbrev M := rootCode
private abbrev K := Match.keyCode
private abbrev L := Match.layoutCode
private abbrev I := encIntBin
private abbrev S := Chain.spinCode
private abbrev A := (Layout × Key) × Int
private abbrev AtomCode := encPair (encPair L K) I

private theorem signed_poly : ComputableInPolyTime TernaryProfile.signed S I := .of_finite _

theorem read_poly : ComputableInPolyTime (fun p : RootMenus × Spin => read p.1 p.2) (encPair M S) encMenu := by
  let hit := snd M S
  let m := fst M S
  exact (beq hit (const 0)).ite m.fst' ((beq hit (const 1)).ite m.snd'.fst' m.snd'.snd')

theorem initial_poly : ComputableInPolyTime (fun p : A => initial p.1.1 p.1.2 p.2) AtomCode M := by
  let data := fst AtomCode S
  let s := signed_poly.comp (snd AtomCode S)
  let x := (contains data.fst'.fst'.fst' data.fst'.snd').ite (s.prod (const 0)) ((const 0).prod s)
  let square := intBin_mul' s s
  let v := intBin_mul' data.snd' square
  have single : ComputableInPolyTime (fun p : A × Spin =>
    [(lane p.1.1.1 p.1.1.2 (TernaryProfile.signed p.2),p.1.2*(TernaryProfile.signed p.2)^2)])
    (encPair AtomCode S) encMenu :=
    (cons' (x.prod v) (const [])).of_enc_eq (fun p => by simp [lane,pow_two])
  let atSpin (s : Spin) := single.comp ((id' (encIn := AtomCode)).prod (const (encOut := S) s))
  exact (atSpin 0).prod ((atSpin 1).prod (atSpin 2))

private abbrev Shift := (Int × Spin) × RootMenus
private abbrev ShiftCode := encPair (encPair I S) M

private theorem shift_poly : ComputableInPolyTime (fun p : Shift => shift p.1.1 p.1.2 p.2) ShiftCode encMenu := by
  let data := fst ShiftCode S
  let t := snd ShiftCode S
  let rows := read_poly.comp (data.snd'.prod t)
  let w := data.fst'.fst'
  let s := signed_poly.comp data.fst'.snd'
  let r := signed_poly.comp t
  let paid := intBin_mul' (intBin_mul' w s) r
  let A := encPair ShiftCode S
  let o := snd A encOffer
  let shifted := o.fst'.prod (intBin_add' o.snd' (paid.comp (fst A encOffer)))
  have each := mapWithInput (f := fun (p : Shift × Spin) (o : Offer) =>
    (o.1,o.2+link p.1.1.1 p.1.1.2 p.2)) rows shifted
  exact flatMapWithInput (f := fun (p : Shift) (t : Spin) =>
    (read p.2 t).map (fun o => (o.1,o.2+link p.1.1 p.1.2 t))) (const (encOut := encList S) alphabet) each

private theorem present_poly : ComputableInPolyTime present encProfile encMenu := by
  let k := snd encProfile encCell
  let A := encPair encProfile encCell
  let emit := cons' (((fst A I).snd'.fst').prod (snd A I)) (const [])
  have row := optionElimWithInput (body := fun (p : Profile × (Coord × Option Int)) (w : Int) =>
    [(p.2.1,w)]) k.snd' (const []) emit
  refine (flatMapWithInput (f := fun (_ : Profile) (p : Coord × Option Int) =>
    p.2.elim [] (fun w => [(p.1,w)])) id' row).of_enc_eq ?_
  intro p
  apply congrArg encMenu
  rw [present,List.filterMap_eq_flatMap_toList]
  apply congrArg (List.flatMap · p)
  funext r
  cases r.2 <;> rfl

private abbrev Fuse := (List Coord × Int) × (RootMenus × RootMenus)
private abbrev FuseCode := encPair (encPair encCoords I) (encPair M M)

private theorem fuse_at_poly : ComputableInPolyTime (fun p : Fuse × Spin =>
    present (table p.1.1.1 [read p.1.2.1 p.2,shift p.1.1.2 p.2 p.1.2.2])) (encPair FuseCode S) encMenu := by
  let env := fst FuseCode S
  let s := snd FuseCode S
  let left := read_poly.comp (env.snd'.fst'.prod s)
  let args := (env.fst'.snd'.prod s).prod env.snd'.snd'
  let right := shift_poly.comp args
  let ks := env.fst'.fst'
  have job : ComputableInPolyTime (fun p : Fuse × Spin =>
    (p.1.1.1,[read p.1.2.1 p.2,shift p.1.1.2 p.2 p.1.2.2])) (encPair FuseCode S) encBatch :=
    ks.prod (cons' left (cons' right (const [])))
  exact present_poly.comp (ComputableInPolyTime.comp (encMid := encBatch) table_poly job)

theorem fuse_poly : ComputableInPolyTime (fun p : Fuse => fuse p.1.1 p.1.2 p.2.1 p.2.2) FuseCode M := by
  let atSpin (s : Spin) := fuse_at_poly.comp ((id' (encIn := FuseCode)).prod (const (encOut := S) s))
  exact (atSpin 0).prod ((atSpin 1).prod (atSpin 2))

#print axioms initial_poly
#print axioms fuse_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
