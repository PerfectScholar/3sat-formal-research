import ReorientedSideStar

namespace CanonicalResidual.Coverage.ReorientedSideStar

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.ChoiceBipartite

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encList encNat
private abbrev RR := encPair R R
private abbrev CR := encPair C R
private abbrev O := encOption encBool

private theorem positiveSigns_poly :
    ComputableInPolyTime (fun r : Clause Nat => r.all Prod.snd) R encBool :=
  allWithInput (id' (encIn := R)) (snd R L).snd'

private theorem centerSyntax_poly : ComputableInPolyTime centerSyntax R encBool :=
  bool_and' (bool_and' (bool_not.comp (listIsEmpty' L)) positiveSigns_poly)
    (unary_le' (length_list L) (const 3))

private theorem centerNames_poly : ComputableInPolyTime centerNames R V :=
  map (fst encNat encBool)

private theorem negativePair_poly : ComputableInPolyTime negativePair R encBool := by
  have neg : ComputableInPolyTime (fun r : Clause Nat => r.all (fun l => !l.2)) R encBool :=
    allWithInput (id' (encIn := R)) (bool_not.comp (snd R L).snd')
  exact bool_and' (decide_eq' (length_list L) (const 2)) neg

private theorem reverseNeeded_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => reverseNeeded p.1 p.2) RR encBool := by
  let r := snd R R
  let head := listHeadDWithInput r (const ((0,false) : Literal Nat))
  have belongs := contains (centerNames_poly.comp (fst R R)) head.fst'
  exact bool_and' (negativePair_poly.comp r) (bool_not.comp belongs)

private theorem orientFrom_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => orientFrom p.1 p.2) RR R :=
  reverseNeeded_poly.ite ((listReverse L).comp (snd R R)) (snd R R)

private theorem raiseCenter_poly :
    ComputableInPolyTime (fun p : Formula × Clause Nat => raiseCenter p.1 p.2) CR C := by
  have rest := filterWithInput (test := fun (p : Formula × Clause Nat) r => !(r == p.2))
    (fst C R) (bool_not.comp (beq (snd CR R) (fst CR R).snd'))
  exact cons' (snd C R) rest

theorem prepare_poly :
    ComputableInPolyTime (fun p : Formula × Clause Nat => prepare p.1 p.2) CR C :=
  mapWithInput (f := fun (p : Formula × Clause Nat) r => orientFrom p.2 r) raiseCenter_poly
    (orientFrom_poly.comp ((fst CR R).snd'.prod (snd CR R)))

private theorem admissible_poly :
    ComputableInPolyTime (fun p : Formula × Clause Nat => admissible p.1 p.2) CR encBool :=
  bool_and' (centerSyntax_poly.comp (snd C R)) (SideProjectionStar.recognizes_poly.comp prepare_poly)

private theorem firstCenter_poly : ComputableInPolyTime firstCenter C (encOption R) :=
  findWithInput (test := admissible) (id' (encIn := C)) admissible_poly

theorem selectInput_poly : ComputableInPolyTime selectInput C (encOption C) := by
  have retry := optionMapWithInput (f := prepare) firstCenter_poly prepare_poly
  exact SideProjectionStar.recognizes_poly.ite (optionSome C) retry

def recognizes (f : Formula) : Bool := (selectInput f).isSome

theorem recognizes_exact (f : Formula) : recognizes f = true ↔ ExtendedFamily f := by
  exact Option.isSome_iff_exists.trans (select_exists_iff f)

theorem recognizes_poly : ComputableInPolyTime recognizes C encBool :=
  selectInput_poly.optionIsSome

/-- One bound includes all unsuccessful center candidates, the selected
rewrite, and the unchanged #400 decision. -/
theorem run_poly : ComputableInPolyTime run C O := by
  apply (optionElimWithInput (body := fun (_ : Formula) g => SideProjection.solveCNF g)
    selectInput_poly (const none) (SideProjection.solveCNF_poly.comp (snd C C))).of_enc_eq
  intro f
  unfold run
  cases selectInput f <;> rfl

/-- The original #400 entry still gets the first opportunity to answer. -/
def portfolio (f : Formula) : Option Bool :=
  (SideProjection.solveCNF f).orElse (fun _ => run f)

theorem portfolio_retains {f : Formula} {b : Bool} (hit : SideProjection.solveCNF f = some b) :
    portfolio f = some b := by
  simp only [portfolio,hit,Option.orElse_some]

theorem portfolio_sound {f : Formula} {b : Bool} (hit : portfolio f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : SideProjection.solveCNF f with
  | none => exact run_sound (by simpa only [portfolio,old,Option.orElse_none] using hit)
  | some a =>
    exact SideProjection.solveCNF_exact (old.trans
      (by simpa only [portfolio,old,Option.orElse_some] using hit))

theorem portfolio_on_extended {f : Formula} (h : ExtendedFamily f) :
    ∃ b, portfolio f = some b ∧ (b = true ↔ f.Satisfiable) := by
  cases old : SideProjection.solveCNF f with
  | some b => exact ⟨b,portfolio_retains old,SideProjection.solveCNF_exact old⟩
  | none =>
    obtain ⟨b,new,correct⟩ := returns_on_extended h
    exact ⟨b,by simp only [portfolio,old,Option.orElse_none,new],correct⟩

theorem portfolio_poly : ComputableInPolyTime portfolio C O :=
  (optionElimWithInput (body := fun (_ : Formula) b => some b)
    SideProjection.solveCNF_poly run_poly ((optionSome encBool).comp (snd C encBool))).of_enc_eq
    (fun f => by cases h : SideProjection.solveCNF f <;> simp only [portfolio,h,Option.orElse_none,
      Option.orElse_some,Option.elim_none,Option.elim_some])

theorem uniform_handoff :
    ComputableInPolyTime recognizes encCNF encBool ∧
    ComputableInPolyTime portfolio encCNF (encOption encBool) ∧
    ∀ f, ExtendedFamily f → ∃ b, portfolio f = some b ∧ (b = true ↔ f.Satisfiable) :=
  ⟨recognizes_poly,portfolio_poly,fun _ h => portfolio_on_extended h⟩

end CanonicalResidual.Coverage.ReorientedSideStar

#print axioms CanonicalResidual.Coverage.ReorientedSideStar.uniform_handoff

