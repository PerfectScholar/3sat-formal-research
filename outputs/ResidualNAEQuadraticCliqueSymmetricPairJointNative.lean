import ResidualNAEQuadraticCliqueSymmetricPairJointEntry
import ResidualNAEQuadraticCliqueSymmetricPairJointTransformNative
import ResidualNAEQuadraticCliqueSymmetricPairExceptionBudgetNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)

set_option maxHeartbeats 380000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev Ks := encKeys
private abbrev Ws := encList encCoupling
private abbrev D := encPair Ws Ks
private abbrev S := ExceptionSet.encState
private abbrev X := List Coupling × List Key
private abbrev G := encPair D S
private abbrev Ok := encOption Ks
private abbrev Ob := encOption B
private abbrev E := encEnergy
private abbrev V := encPair (encPair I I) (encPair I (encPair I I))
private abbrev M := encPair (encPair Ks Ks) V
private abbrev Ss := encList encSpin
private abbrev Sss := encList Ss
private abbrev Core := List Coupling × (List Key × List Key)
private abbrev Info := encPair Ws (encPair Ks Ks)
private abbrev Req := Core × (Model × (List Spin × Int))
private abbrev R := encPair Info (encPair M (encPair Ss I))
private abbrev Base := encPair Info I
private abbrev P := encPair Info (encPair M I)
private abbrev Input := encPair (encPair D I) Ks
private abbrev Source := (X × Int) × List Key

theorem select_poly (k : Nat) : ComputableInPolyTime (fun p : X => select k p.1 p.2) D Ok := by
  let ctx := fst D S
  let s := snd D S
  let packed := (flatten K).comp s.snd'
  let lower := binary_lt' (const k) ((length_list_binary Ks).comp s.snd')
  let upper := binary_le' ((length_list_binary K).comp packed) (const k)
  let refineSet := (ExceptionSet.bounded_poly k).comp ctx
  have use : ComputableInPolyTime (fun p : X × State =>
      if k < p.2.2.length then none else
        if p.2.2.flatten.length ≤ k then some p.2.2.flatten else bounded p.1.1 k p.1.2) G Ok :=
    ite_decide lower (const none) (ite_decide upper ((optionSome Ks).comp packed) refineSet)
  exact use.comp ((id' (encIn := D)).prod ExceptionSet.run_poly)

private theorem first_poly : ComputableInPolyTime first Ks K :=
  listGetDWithInput id' (const (encOut := encUnary) 0) (0,0)

theorem conditioned_poly : ComputableInPolyTime
    (fun p : Req => conditioned p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) R B := by
  let src := fst Info (encPair M (encPair Ss I))
  let dst := snd Info (encPair M (encPair Ss I))
  let ps := src.snd'.fst'
  let root := first_poly.comp ps
  let xs := src.snd'.snd'
  let es := src.fst'
  let m := dst.fst'
  let t := dst.snd'.snd'
  let js := (zip K encSpin).comp (ps.prod dst.snd'.fst')
  let fixed := fixed_cost_poly.comp (es.prod js)
  let fields := loads_poly.comp ((es.prod js).prod xs)
  let wire := set_fields_poly.comp (es.prod (root.prod fields))
  let left := ClassCounts.net_reaches_poly.comp (m.prod t)
  let right := Pinned.pinned_reaches_poly.comp ((wire.prod root).prod (m.prod (intBin_sub' t fixed)))
  refine (((listIsEmpty' K).comp ps).ite left right).of_enc_eq ?_
  rintro ⟨⟨e,p,z⟩,m,w,d⟩
  cases p <;> rfl

private theorem configs_poly (k : Nat) :
    ComputableInPolyTime (configurations k) encUnary Sss :=
  listGetDWithInput (const (encOut := encList Sss) ((List.range (k+1)).map representatives)) id' []

private theorem remain_poly : ComputableInPolyTime (fun p : List Key × List Key => remain p.1 p.2)
    (encPair Ks Ks) Ks := by
  let ctx := fst (encPair Ks Ks) K
  let w := snd (encPair Ks Ks) K
  exact filterWithInput (test := fun (p : List Key × List Key) q => !(p.2.contains q))
    (fst Ks Ks) (bool_not.comp (contains ctx.snd' w))

theorem for_pins_poly (k : Nat) :
    ComputableInPolyTime (fun p : Source => forPins k p.1.1.1 p.1.1.2 p.2 p.1.2) Input B := by
  let front := fst (encPair D I) Ks
  let pins := snd (encPair D I) Ks
  let xs := remain_poly.comp (front.fst'.snd'.prod pins)
  have prep : ComputableInPolyTime (fun p : Source => ((p.1.1.1,p.2,remain p.1.1.2 p.2),p.1.2)) Input Base :=
    (front.fst'.fst'.prod (pins.prod xs)).prod front.snd'
  let info := fst Info I
  let m := ExceptionSet.model_poly.comp (info.fst'.prod info.snd'.snd')
  have meet : ComputableInPolyTime (fun p : Core × Int =>
      (p.1,model p.1.1 p.1.2.2,p.2)) Base P := info.prod (m.prod (snd Info I))
  let ctx := fst P Ss
  let zs := snd P Ss
  let term := conditioned_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (zs.prod ctx.snd'.snd')))
  let config := (configs_poly k).comp ((length_list K).comp (fst Info (encPair M I)).snd'.fst')
  have scan := anyWithInput (test := fun (p : Core × (Model × Int)) zs =>
    conditioned p.1.1 p.1.2.1 p.1.2.2 p.2.1 zs p.2.2) config term
  exact ((scan.comp meet).comp prep).of_enc_eq (fun _ => rfl)

theorem search_poly (k : Nat) :
    ComputableInPolyTime (fun p : X × Int => search k p.1.1 p.1.2 p.2) (encPair D I) Ob := by
  let guard := RootDebit.symmetric_bias_poly.comp (fst D I)
  let picks := (select_poly k).comp (fst D I)
  let run := optionMapWithInput (f := fun (p : X × Int) pins => forPins k p.1.1 p.1.2 pins p.2)
    picks (for_pins_poly k)
  exact guard.ite run (const none)

private theorem prior_poly : ComputableInPolyTime (fun p : X => Pinned.combinedPin p.1 p.2) D B := by
  let m := ClassCounts.discover_poly
  let f := ClassCounts.fits_poly.comp ((id' (encIn := D)).prod m)
  let c := (ClassCounts.net_reaches_poly.comp (m.prod (const (-1))))
  exact bool_or' Pinned.pin_check_poly (bool_or' (bool_and' f (bool_not.comp c))
    (bool_or' RootDebit.Peel.iterated_check_poly TernaryProfile.profile_check_poly))

theorem recognize_with_joint_poly (k : Nat) :
    ComputableInPolyTime (recognizeWithJoint k) E (encOption E) := by
  let bad := (search_poly k).comp ((id' (encIn := D)).prod (const (-1)))
  let use := beq bad (const (encOut := Ob) (some false))
  exact recognize_with_poly (bool_or' use prior_poly)

#print axioms select_poly
#print axioms conditioned_poly
#print axioms for_pins_poly
#print axioms search_poly
#print axioms recognize_with_joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint
