import ResidualScopeGuardStarConsequences

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev PH := encList C
private abbrev S := encPair N C
private abbrev P := encPair N PH
private abbrev PS := encList P
abbrev encSetup : Setup ↪ List Bool := encPair C (encPair (encList S) C)

private theorem vars_poly : ComputableInPolyTime (CNF.distinctVars (V := Nat)) C (encList N) :=
  CNF.computableInPolyTime_distinctVars N

theorem catalog_poly : ComputableInPolyTime catalog C C :=
  (AutarkyProfile.dedup_poly R).comp (GuardPrivate.catalog_poly.comp vars_poly)

theorem setup_poly : ComputableInPolyTime setup C encSetup := by
  have groups := mapWithInput (f := fun (f : CNF Nat) v => (v,Discovered.star f v)) vars_poly
    ((snd C N).prod Discovered.star_poly)
  exact LocalBinary.start_poly.fst'.prod (groups.prod catalog_poly)

private theorem branch_poly (bit : Bool) : ComputableInPolyTime
    (fun p : CNF Nat × Star => branch p.1 p.2 bit) (encPair C S) C := by
  let s := snd C S
  have inner := (CommonPivot.branch_poly bit).comp (s.snd'.prod s.fst')
  exact listAppend' (fst C S) inner

private theorem panel_poly : ComputableInPolyTime
    (fun p : CNF Nat × Star => panel p.1 p.2) (encPair C S) P :=
  (snd C S).fst'.prod (cons' (branch_poly false) (cons' (branch_poly true) (const [])))

private theorem panels_poly : ComputableInPolyTime
    (fun p : Setup × CNF Nat => panels p.1 p.2) (encPair encSetup C) PS := by
  let p := fst encSetup C
  let shared := encPair C (encList S)
  have core := listAppend' p.fst' (snd encSetup C)
  have one := panel_poly.comp ((fst shared S).fst'.prod (snd shared S))
  have scan := mapWithInput (f := fun (p : CNF Nat × List Star) s => panel p.1 s) (snd C (encList S)) one
  exact scan.comp (core.prod p.snd'.fst')

private theorem touches_poly : ComputableInPolyTime
    (fun p : Nat × Clause Nat => CommonPivot.touches p.1 p.2) (encPair N R) B :=
  anyWithInput (test := fun (p : Nat × Clause Nat) (l : Literal Nat) => l.1 == p.1)
    (snd N R) (beq (snd (encPair N R) L).fst' (fst (encPair N R) L).fst')

private theorem accepts_poly : ComputableInPolyTime
    (fun p : Panels × Clause Nat => accepts p.1 p.2) (encPair P R) B := by
  let pivot := fst P R
  let row := snd P R
  exact bool_and' (bool_not.comp (touches_poly.comp (pivot.fst'.prod row)))
    (JointPhaseHull.common_poly.comp (pivot.snd'.prod row))

private abbrev Frame := List Panels × (CNF Nat × CNF Nat)
private abbrev F := encPair PS (encPair C C)

private theorem filter_poly : ComputableInPolyTime
    (fun p : Frame => p.2.2.filter (keep p.1 p.2.1)) F C := by
  let ctx := fst F R
  let row := snd F R
  have prior := contains ctx.snd'.fst' row
  have read := (snd (encPair F R) P).prod (fst (encPair F R) P).snd'
  have applies := anyWithInput (test := fun (p : Frame × Clause Nat) w => accepts w p.2)
    ctx.fst' (accepts_poly.comp read)
  exact filterWithInput (test := fun (p : Frame) r => keep p.1 p.2.1 r)
    (snd PS (encPair C C)).snd' (bool_or' prior applies)

attribute [local irreducible] panels keep in
theorem grow_poly : ComputableInPolyTime
    (fun p : Setup × CNF Nat => grow p.1 p.2) (encPair encSetup C) C := by
  have init : ComputableInPolyTime (fun p : Setup × CNF Nat => (panels p.1 p.2,p.2,p.1.2.2))
      (encPair encSetup C) F :=
    panels_poly.prod ((snd encSetup C).prod (fst encSetup C).snd'.snd')
  exact (filter_poly.comp init).of_enc_eq (fun _ => rfl)

theorem closure_poly : ComputableInPolyTime closure C C := by
  have count := (length_list R).comp catalog_poly
  have computation := iterateWith (par := setup) (step := grow) setup_poly count (const ([] : CNF Nat))
    grow_poly catalog_poly.polyBounded_length (fun f i _ =>
      length_encList_sublist R (rounds_sublist (setup f) i))
  exact computation

private theorem widthCheck_poly : ComputableInPolyTime widthCheck C B := by
  unfold widthCheck
  fun_prop

theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => finish p.1 p.2)
    (encPair C C) (encOption B) := by
  let f := fst C C
  let l := snd C C
  have binary := TwoSAT.computableInPolyTime_solve.comp (listAppend' (LocalBinary.start_poly.fst'.comp f) l)
  have stronger := LocalBinary.tryBinary_poly.comp (listAppend' f l)
  exact binary.ite stronger (const (some false))

attribute [local irreducible] finish closure widthCheck in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  have input : ComputableInPolyTime (fun f : CNF Nat => (f,closure f)) C (encPair C C) :=
    id'.prod closure_poly
  exact (widthCheck_poly.ite (finish_poly.comp input) (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
