import ResidualScopeGuardStarSelection

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev NS := encList N
private abbrev F := encList C
private abbrev B := encBool

private theorem vars_poly : ComputableInPolyTime (CNF.distinctVars (V := Nat)) C NS :=
  CNF.computableInPolyTime_distinctVars N

theorem pivots_poly : ComputableInPolyTime pivots C NS :=
  filterWithInput (test := fun (f : CNF Nat) v => Discovered.eligible f v) vars_poly Discovered.eligible_poly

private theorem choices_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => choices p.1 p.2)
    (encPair NS R) NS := by
  let input := encPair NS R
  have names : ComputableInPolyTime (fun r : Clause Nat => (r.map Prod.fst).dedup) R NS :=
    (AutarkyProfile.dedup_poly N).comp (map (fst N B))
  exact filterWithInput (test := fun (p : List Nat × Clause Nat) v => p.1.contains v)
    (names.comp (snd NS R)) (contains (fst input N).fst' (snd input N))

private theorem pairs_poly : ComputableInPolyTime pairs NS C := by
  let input := encPair NS N
  let word := encPair input N
  have different : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => p.2 != p.1.2) word B :=
    bool_not.comp (beq (snd input N) (fst input N).snd')
  have other := filterWithInput (test := fun (p : List Nat × Nat) w => w != p.2) (fst NS N) different
  have pair : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => [(p.1.2,false),(p.2,false)]) word R :=
    cons' ((fst input N).snd'.prod (const false))
      (cons' ((snd input N).prod (const false)) (const []))
  have side := mapWithInput (f := fun (p : List Nat × Nat) w => [(p.2,false),(w,false)]) other pair
  exact flatMapWithInput (f := fun (ns : List Nat) v =>
    (ns.filter fun w => w != v).map fun w => [(v,false),(w,false)]) id' side

private theorem rowBoard_poly : ComputableInPolyTime rowBoard NS C := by
  have marked : ComputableInPolyTime (fun v : Nat => (v,true)) N L := id'.prod (const true)
  exact cons' (map marked) pairs_poly

theorem board_poly : ComputableInPolyTime board C C := by
  have pending : ComputableInPolyTime Discovered.pending C C := LocalBinary.start_poly.snd'
  let input := encPair NS C
  have make := rowBoard_poly.comp (choices_poly.comp ((fst input R).fst'.prod (snd input R)))
  have generate := flatMapWithInput (f := fun (p : List Nat × CNF Nat) r => rowBoard (choices p.1 r))
    (snd NS C) make
  exact generate.comp (pivots_poly.prod pending)

theorem selectBoard_poly : ComputableInPolyTime selectBoard C (encOption C) := by
  have s := LocalBinary.saturate_poly
  have empty := (listIsEmpty' R).comp s.snd'
  have sat := TwoSAT.computableInPolyTime_solve.comp s.fst'
  exact (bool_and' empty sat).ite ((optionSome C).comp s.fst') (const none)

private theorem selected_poly : ComputableInPolyTime
    (fun p : CNF Nat × CNF Nat => selected p.1 (TwoSAT.assignment p.2)) (encPair C C) Distributed.encNetwork := by
  let input := encPair C C
  have chosen : ComputableInPolyTime
      (fun p : CNF Nat × CNF Nat => picked p.1 (TwoSAT.assignment p.2)) input NS :=
    filterWithInput (test := fun (p : CNF Nat × CNF Nat) v => TwoSAT.assignment p.2 v)
      (pivots_poly.comp (fst C C))
      (TwoSAT.computableInPolyTime_assignment.comp ((fst input N).snd'.prod (snd input N)))
  have body : ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
      (picked p.1 (TwoSAT.assignment p.2)).map (Discovered.star p.1)) input F :=
    mapWithInput (f := fun (p : CNF Nat × CNF Nat) v => Discovered.star p.1 v) chosen
      (Discovered.star_poly.comp ((fst input N).fst'.prod (snd input N)))
  exact (LocalBinary.start_poly.fst'.comp (fst C C)).prod body

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  have branch := Distributed.solve_poly.comp selected_poly
  have core := optionElimWithInput
    (body := fun f plan => Distributed.solve (selected f (TwoSAT.assignment plan)))
    (selectBoard_poly.comp board_poly) (const none) branch
  apply core.of_enc_eq
  intro f
  cases h : selectBoard (board f) <;> simp [solve,h]

def solveWithSelection (f : CNF Nat) : Option Bool :=
  match solve f with
  | some b => some b
  | none => Discovered.solve f

theorem solveWithSelection_exact {f : CNF Nat} {answer : Bool} (h : solveWithSelection f = some answer) :
    answer = true ↔ f.Satisfiable := by
  cases found : solve f with
  | none => exact Discovered.solve_exact (by simpa [solveWithSelection,found] using h)
  | some b =>
    have same : b = answer := by simpa [solveWithSelection,found] using h
    exact same ▸ solve_exact found

theorem keeps_selection {f : CNF Nat} {b : Bool} (h : solve f = some b) :
    solveWithSelection f = some b := by simp [solveWithSelection,h]

theorem keeps_discovered {f : CNF Nat} {b : Bool} (h : Discovered.solve f = some b) :
    solveWithSelection f = some b := by
  cases old : solve f with
  | none => simpa [solveWithSelection,old] using h
  | some c =>
    have matchAnswer : c = b :=
      Bool.eq_iff_iff.mpr ((solve_exact old).trans (Discovered.solve_exact h).symm)
    simp [solveWithSelection,old,matchAnswer]

theorem solveWithSelection_poly : ComputableInPolyTime solveWithSelection C (encOption B) := by
  have core := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) solve_poly
    Discovered.solve_poly ((optionSome B).comp (snd C B))
  apply core.of_enc_eq
  intro f
  cases h : solve f <;> simp [solveWithSelection,h]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection
