import ResidualOrientedLinkBatch
import ResidualFourLiteralCollapseNative

namespace CanonicalResidual.OrientedLinkBatch

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000
set_option maxRecDepth 21000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair C N
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J

private theorem side_poly (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => side p.1 p.2 b) I C := by
  let sig := (fst I R).snd'.prod (const (encOut := B) b)
  exact filterWithInput (fst C N) (contains (snd I R) sig)

private theorem incident_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => incident p.1 p.2)
    (encPair N R) B :=
  anyWithInput (snd N R) (beq (snd (encPair N R) L).fst' (fst (encPair N R) L).fst')

private theorem offer_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => offer p.1 p.2) I (encOption J) := by
  let pa := side_poly true
  let pb := side_poly false
  let p := (headD (encA := R) (encL := encList R) []).comp pa
  let n := (headD (encA := R) (encL := encList R) []).comp pb
  let one := beq ((length_list R).comp pa) (const (encOut := encUnary) 1)
  let two := beq ((length_list R).comp pb) (const (encOut := encUnary) 1)
  let long := beq ((length_list L).comp p) (const (encOut := encUnary) 3)
  let short := beq ((length_list L).comp n) (const (encOut := encUnary) 2)
  let accepted := bool_and' (bool_and' one two) (bool_and' long short)
  let job := (snd C N).prod (p.prod n)
  let program := accepted.ite ((optionSome J).comp job) (const none)
  apply program.of_enc_eq
  rintro ⟨f,v⟩
  apply congrArg (encOption J)
  symm
  change (if (((side f v true).length == 1 && (side f v false).length == 1) &&
    (((side f v true).headD []).length == 3 && ((side f v false).headD []).length == 2)) then
    some (v,(side f v true).headD [],(side f v false).headD []) else none) = offer f v
  unfold offer
  generalize side f v true = ps
  generalize side f v false = ns
  rcases ps with _ | ⟨p,_ | ⟨p',ps⟩⟩ <;>
    rcases ns with _ | ⟨n,_ | ⟨n',ns⟩⟩ <;> simp

theorem proposed_poly : ComputableInPolyTime proposed C Js := by
  let single : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Job => [p.2]) (encPair I J) Js :=
    cons' (snd I J) (const (encOut := Js) [])
  let rows := optionElimWithInput (body := fun (_ : CNF Nat × Nat) j => [j]) offer_poly (const []) single
  have decoded : ComputableInPolyTime (fun p : CNF Nat × Nat => (offer p.1 p.2).toList) I Js :=
    rows.of_enc_eq (fun p => by apply congrArg Js; cases offer p.1 p.2 <;> rfl)
  let scan := flatMapWithInput (f := fun f v => (offer f v).toList)
    (CNF.computableInPolyTime_distinctVars N) decoded
  exact scan.of_enc_eq (fun f => by rw [proposed,List.filterMap_eq_flatMap_toList])

private theorem isolated_poly : ComputableInPolyTime (fun p : List Job × Job => isolated p.1 p.2) (encPair Js J) B := by
  let E := encPair (encPair Js J) J
  let j := (fst (encPair Js J) J).snd'
  let k := snd (encPair Js J) J
  let left := bool_not.comp (incident_poly.comp (k.fst'.prod j.snd'.fst'))
  let right := bool_not.comp (incident_poly.comp (k.fst'.prod j.snd'.snd'))
  exact allWithInput (fst Js J) (bool_or' (beq k.fst' j.fst') (bool_and' left right))

theorem selected_poly : ComputableInPolyTime selected C Js := by
  let p := fst Js J
  let row := snd Js J
  let keep := filterWithInput (test := fun js j => isolated js j) id' (isolated_poly.comp (p.prod row))
  exact keep.comp proposed_poly

private theorem outside_poly : ComputableInPolyTime (fun p : List Job × Clause Nat => outside p.1 p.2)
    (encPair Js R) B := by
  let p := fst (encPair Js R) J
  let j := snd (encPair Js R) J
  exact allWithInput (fst Js R) (bool_not.comp (incident_poly.comp (j.fst'.prod p.snd')))

private theorem emit_poly : ComputableInPolyTime emit J R := by
  let n := fst N (encPair R R)
  let p := (snd N (encPair R R)).fst'
  let q := (snd N (encPair R R)).snd'
  let erased : ComputableInPolyTime (fun x : Clause Nat × Literal Nat => BoundedInputResolution.without x.2 x.1)
      (encPair R L) R :=
    filterWithInput (fst R L) (bool_not.comp (beq (snd (encPair R L) L) (fst (encPair R L) L).snd'))
  let left := erased.comp (p.prod (n.prod (const true)))
  let right := erased.comp (q.prod (n.prod (const false)))
  exact (AutarkyProfile.dedup_poly L).comp (listAppend' left right)

theorem applyJobs_poly : ComputableInPolyTime (fun p : List Job × CNF Nat => applyJobs p.2 p.1)
    (encPair Js C) C := by
  let args := (fst (encPair Js C) R).fst'.prod (snd (encPair Js C) R)
  let own := filterWithInput (test := fun (p : List Job × CNF Nat) r => outside p.1 r)
    (snd Js C) (outside_poly.comp args)
  let new := (map emit_poly).comp (fst Js C)
  exact listAppend' own new

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  applyJobs_poly.comp (selected_poly.prod id')

end CanonicalResidual.OrientedLinkBatch
