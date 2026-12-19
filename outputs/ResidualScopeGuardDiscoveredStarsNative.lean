import ResidualScopeGuardDiscoveredStars

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Discovered

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev NS := encList N
private abbrev F := encList C
private abbrev B := encBool
private abbrev A := encPair C N

private theorem vars_poly : ComputableInPolyTime (CNF.distinctVars (V := Nat)) C NS :=
  CNF.computableInPolyTime_distinctVars N

private theorem base_poly : ComputableInPolyTime base C C := LocalBinary.start_poly.fst'
private theorem pending_poly : ComputableInPolyTime pending C C := LocalBinary.start_poly.snd'

private theorem touches_poly : ComputableInPolyTime
    (fun p : Nat × Clause Nat => CommonPivot.touches p.1 p.2) (encPair N R) B :=
  anyWithInput (test := fun (p : Nat × Clause Nat) (l : Literal Nat) => l.1 == p.1)
    (snd N R) (beq (snd (encPair N R) L).fst' (fst (encPair N R) L).fst')

theorem star_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => star p.1 p.2) A C := by
  refine filterWithInput (test := fun (p : CNF Nat × Nat) r => CommonPivot.touches p.2 r)
    (pending_poly.comp (fst C N)) ?_
  exact touches_poly.comp ((fst A R).snd'.prod (snd A R))

private theorem exterior_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => exterior p.1 p.2) A NS := by
  refine filterWithInput (test := fun (p : CNF Nat × Nat) w => w != p.2)
    (vars_poly.comp star_poly) ?_
  exact bool_not.comp (beq (snd A N) (fst A N).snd')

theorem eligible_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => eligible p.1 p.2) A B := by
  have baseNames := vars_poly.comp (base_poly.comp (fst C N))
  have off := bool_not.comp (contains baseNames (snd C N))
  have nonempty := bool_not.comp ((listIsEmpty' R).comp star_poly)
  have accepted := optionIsSome (Distributed.projectOne_poly.comp (star_poly.prod exterior_poly))
  exact bool_and' off (bool_and' nonempty accepted)

theorem candidates_poly : ComputableInPolyTime candidates C F := by
  have pivots := filterWithInput (test := fun (f : CNF Nat) v => eligible f v) vars_poly eligible_poly
  have output := mapWithInput (f := fun (f : CNF Nat) v => star f v) pivots star_poly
  exact (AutarkyProfile.dedup_poly C).comp output

private theorem included_poly : ComputableInPolyTime
    (fun p : CNF Nat × CNF Nat => included p.1 p.2) (encPair C C) B :=
  allWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.contains r)
    (fst C C) (contains (fst (encPair C C) R).snd' (snd (encPair C C) R))

private theorem strict_poly : ComputableInPolyTime
    (fun p : CNF Nat × CNF Nat => strict p.1 p.2) (encPair C C) B :=
  bool_and' included_poly (bool_not.comp (included_poly.comp ((snd C C).prod (fst C C))))

theorem maximal_poly : ComputableInPolyTime maximal F F := by
  let input := encPair F C
  have strictFrom : ComputableInPolyTime
      (fun p : (List (CNF Nat) × CNF Nat) × CNF Nat => strict p.1.2 p.2) (encPair input C) B :=
    strict_poly.comp ((fst input C).snd'.prod (snd input C))
  have larger := anyWithInput (test := fun (p : List (CNF Nat) × CNF Nat) h => strict p.2 h)
    (fst F C) strictFrom
  exact filterWithInput (test := fun (gs : List (CNF Nat)) g => !(gs.any (strict g)))
    id' (bool_not.comp larger)

theorem groups_poly : ComputableInPolyTime groups C F := maximal_poly.comp candidates_poly

theorem coverage_poly : ComputableInPolyTime coverage C B := by
  have rows : ComputableInPolyTime (fun f : CNF Nat => (groups f).flatten) C C := (flatten R).comp groups_poly
  have test := contains (rows.comp (fst C R)) (snd C R)
  exact allWithInput (test := fun (f : CNF Nat) r => (groups f).flatten.contains r) pending_poly test

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  have p : ComputableInPolyTime layout C Distributed.encNetwork := base_poly.prod groups_poly
  exact coverage_poly.ite (Distributed.solve_poly.comp p) (const none)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Discovered
