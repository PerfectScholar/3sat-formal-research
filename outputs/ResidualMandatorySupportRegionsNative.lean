import ResidualMandatorySupportRegionsErase

namespace CanonicalResidual.SeedAutarky.OmissionGraph.Regions

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable (Rows encRows build build_poly path_poly)
open LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic (solve_poly)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encList N
private abbrev Q := encReport
private abbrev Entry := encPair L Q
private abbrev T := encList Entry
abbrev encGraph := encPair V encRows

set_option maxHeartbeats 1200000

theorem lookup_poly : ComputableInPolyTime (fun p : Reports × Lit => lookup p.1 p.2) (encPair T L) Q := by
  let A := encPair T L
  have find := findWithInput (test := fun (p : Reports × Lit) e => e.1 == p.2)
    (fst T L) (beq (snd A Entry).fst' (fst A Entry).snd')
  apply (optionElimWithInput (body := fun (_ : Reports × Lit) (e : Lit × Report) => e.2)
    find (const (encOut := Q) (false,[])) ((snd A Entry).snd')).of_enc_eq
  intro p
  unfold lookup
  cases p.1.find? (fun e => e.1 == p.2) <;> rfl

private theorem requires_poly : ComputableInPolyTime (fun p : (Reports × Nat) × Nat =>
    requires p.1.1 p.1.2 p.2) (encPair (encPair T N) N) B := by
  let P := encPair T N
  let x := fst P N
  let y := snd P N
  let query := cons' y (const ([] : Names))
  have one (sign : Bool) := lookup_poly.comp (x.fst'.prod (x.snd'.prod (const sign)))
  have blocked (sign : Bool) := bool_not.comp (allows_poly.comp ((one sign).prod query))
  exact bool_and' (blocked false) (blocked true)

private theorem hornOn_poly : ComputableInPolyTime (fun p : Names × Reports => hornOn p.1 p.2)
    (encPair V T) C := by
  let A := encPair V T
  let P := encPair A N
  let parent := fst P N
  let dest := snd P N
  have list := filterWithInput (test := fun (p : (Names × Reports) × Nat) v => requires p.1.2 p.2 v)
    (fst A N).fst' (requires_poly.comp ((parent.fst'.snd'.prod parent.snd').prod dest))
  have row := cons' (parent.snd'.prod (const (encOut := B) false))
    (cons' (dest.prod (const (encOut := B) true)) (const (encOut := R) ([] : Marks)))
  have lines := mapWithInput (f := fun (p : (Names × Reports) × Nat) v => implication p.2 v) list row
  exact flatMapWithInput (f := fun (p : Names × Reports) u =>
    (p.1.filter (requires p.2 u)).map (implication u)) (fst V T) lines

attribute [local irreducible] hornOn catalog in
private theorem horn_poly : ComputableInPolyTime horn C C := by
  have ns : ComputableInPolyTime CNF.distinctVars C V := CNF.computableInPolyTime_distinctVars N
  have input : ComputableInPolyTime (fun f : CNF Nat => (f.distinctVars,catalog f)) C (encPair V T) :=
    ns.prod catalog_poly
  have emit : ComputableInPolyTime (fun f : CNF Nat => hornOn f.distinctVars (catalog f)) C C :=
    hornOn_poly.comp input
  exact emit.of_enc_eq (fun _ => rfl)

attribute [local irreducible] horn build in
theorem setup_poly : ComputableInPolyTime setup C encGraph := by
  have ns : ComputableInPolyTime CNF.distinctVars C V := CNF.computableInPolyTime_distinctVars N
  have rows : ComputableInPolyTime (fun f : CNF Nat => (build (horn f)).2) C encRows :=
    (build_poly.comp horn_poly).snd'
  exact (ns.prod rows).of_enc_eq (fun _ => rfl)

private theorem region_poly : ComputableInPolyTime (fun p : Graph × Nat => region p.1 p.2)
    (encPair encGraph N) V := by
  let O := encPair encGraph N
  let fr := fst O N
  let u := fr.snd'.prod (const (encOut := B) true)
  let v := (snd O N).prod (const (encOut := B) true)
  have reach := path_poly.comp (fr.fst'.snd'.prod (u.prod v))
  exact filterWithInput (test := fun (p : Graph × Nat) w => reaches p.1 p.2 w)
    (fst encGraph N).fst' reach

theorem regions_poly : ComputableInPolyTime regions encGraph (encList V) :=
  (AutarkyProfile.dedup_poly V).comp
    (mapWithInput (f := fun (g : Graph) v => region g v) (fst V encRows) region_poly)

private theorem touches_poly : ComputableInPolyTime
    (fun p : Names × Clause Nat => UniformAutarky.touches p.1 p.2) (encPair V R) B := by
  let A := encPair V R
  exact anyWithInput (test := fun (p : Names × Clause Nat) l => p.1.contains l.1)
    (snd V R) (contains (fst A L).fst' (snd A L).fst')

theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × Names => project p.1 p.2) (encPair C V) C := by
  let A := encPair C V
  let E := encPair A R
  have used := filterWithInput (test := fun (p : CNF Nat × Names) r => UniformAutarky.touches p.2 r)
    (fst C V) (touches_poly.comp ((fst A R).snd'.prod (snd A R)))
  have keep := filterWithInput (test := fun (p : (CNF Nat × Names) × Clause Nat) l => p.1.2.contains l.1)
    (snd A R) (contains (fst E L).fst'.snd' (snd E L).fst')
  exact mapWithInput (f := fun (p : CNF Nat × Names) r => r.filter (fun l => p.2.contains l.1)) used keep

private theorem admitted_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => admitted p.1 p.2) (encPair C V) B := by
  have check : ComputableInPolyTime testProjection C B :=
    bool_and' (computableInPolyTime_all_length_le 2) (bool_not.comp build_poly.fst')
  exact check.comp project_poly

theorem domain_poly : ComputableInPolyTime domain C V := by
  have scan := filterWithInput (test := fun (f : CNF Nat) ns => admitted f ns)
    (regions_poly.comp setup_poly) admitted_poly
  exact (flatten N).comp scan

attribute [local irreducible] domain in
theorem erase_poly : ComputableInPolyTime erase C C := by
  have input : ComputableInPolyTime (fun f : CNF Nat => (f,domain f)) C (encPair C V) := id'.prod domain_poly
  exact (UniformAutarky.erase_poly.comp input).of_enc_eq (fun _ => rfl)

theorem process_poly : ComputableInPolyTime process C (encOption B) := solve_poly.comp erase_poly

end CanonicalResidual.SeedAutarky.OmissionGraph.Regions
