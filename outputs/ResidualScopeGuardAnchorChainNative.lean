import ResidualScopeGuardAnchorChainDecision

/-! Account for all recognition, threshold construction and binary decisions. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.Unate (flip)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev T := encPair C R
private abbrev Q := encPair (encPair C V) R
private abbrev O := encOption B

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem links_poly : ComputableInPolyTime links R C := by
  have row : ComputableInPolyTime (fun p : Lit × Lit => [flip p.1,p.2]) (encPair L L) R :=
    cons' (flip_poly.comp (fst L L)) (cons' (snd L L) (const []))
  have pairs := (zip L L).comp ((id' (encIn := R)).prod (listTail L))
  exact (map row).comp pairs

theorem phase_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => phase p.1 p.2) (encPair R U) R := by
  have front := listTakeWithInput (fst R U) (snd R U)
  have back := listDropWithInput (fst R U) (snd R U)
  exact listAppend' ((map flip_poly).comp front) back

theorem cuts_poly : ComputableInPolyTime cuts R (encList U) :=
  ComputableInPolyTime.range.comp (unary_add' (length_list L) (const 1))

private theorem hit_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => hit p.1 p.2)
    (encPair V R) B :=
  anyWithInput (snd V R) (contains (fst (encPair V R) L).fst' (snd (encPair V R) L).fst')

private theorem short_poly : ComputableInPolyTime GuardFactor.short R B :=
  unary_le' (length_list L) (const 2)

private theorem names_poly : ComputableInPolyTime (List.map (Prod.fst : Lit → Nat)) R V :=
  map (fst N B)

theorem covers_poly : ComputableInPolyTime covers T B := by
  let current := snd T R
  have narrow := unary_le' ((length_list L).comp current) (const 3)
  have onChain := hit_poly.comp ((names_poly.comp (fst T R).snd').prod current)
  exact allWithInput
    (test := fun (p : Trial) r => GuardFactor.short r ||
      (decide (r.length ≤ 3) && hit (p.2.map Prod.fst) r))
    (fst C R) (bool_or' (short_poly.comp current) (bool_and' narrow onChain))

theorem admits_poly : ComputableInPolyTime admits T B :=
  bool_and' covers_poly (JointPivot.implies_poly.comp
    (((filter short_poly).comp (fst C R)).prod (links_poly.comp (snd C R))))

private theorem remove_hit_poly : ComputableInPolyTime
    (fun p : Trial => p.1.filter (fun r => !(r.any p.2.contains))) T C := by
  let rowInput := encPair T R
  let member := contains (fst rowInput L).fst'.snd' (snd rowInput L)
  have used : ComputableInPolyTime (fun p : Trial × Clause Nat => p.2.any p.1.2.contains) rowInput B :=
    anyWithInput (test := fun (p : Trial × Clause Nat) (l : Lit) => p.1.2.contains l)
    (snd T R) member
  have keep : ComputableInPolyTime (fun p : Trial × Clause Nat => !(p.2.any p.1.2.contains)) rowInput B :=
    bool_not.comp used
  change ComputableInPolyTime _ T (encList R)
  exact filterWithInput (encA := R) (encIn := T)
    (test := fun (p : Trial) r => !(r.any p.2.contains)) (fst C R) keep

private theorem erase_poly : ComputableInPolyTime
    (fun p : List Nat × Clause Nat => p.2.filter (fun l => !p.1.contains l.1)) (encPair V R) R :=
  filterWithInput (snd V R) (bool_not.comp (contains (fst (encPair V R) L).fst' (snd (encPair V R) L).fst'))

theorem remainder_poly : ComputableInPolyTime (fun p : Trial => remainder p.2 p.1) T C := by
  have fields : ComputableInPolyTime (fun p : Trial × Clause Nat => (p.1.2.map Prod.fst,p.2))
      (encPair T R) (encPair V R) := (names_poly.comp (fst T R).snd').prod (snd T R)
  unfold remainder
  exact mapWithInput (encA := R) (encB := R)
    (f := fun (p : Trial) r => r.filter (fun l => !(p.2.map Prod.fst).contains l.1))
    remove_hit_poly (erase_poly.comp fields)

theorem condition_poly : ComputableInPolyTime condition T C := by
  have units : ComputableInPolyTime (fun p : Trial => p.2.map fun l => [l]) T C :=
    (map (cons' (id' (encIn := L)) (const []))).comp (snd C R)
  exact listAppend' units remainder_poly

theorem solveCut_poly : ComputableInPolyTime (fun p : Trial × Nat => solveCut p.1 p.2) (encPair T U) B := by
  have pins := phase_poly.comp ((fst T U).snd'.prod (snd T U))
  exact TwoSAT.computableInPolyTime_solve.comp (condition_poly.comp ((fst T U).fst'.prod pins))

theorem solve_poly : ComputableInPolyTime solve T O := by
  have someResult := (optionSome B).comp (anyWithInput (cuts_poly.comp (snd C R)) solveCut_poly)
  exact admits_poly.ite someResult (const none)

theorem run_poly : ComputableInPolyTime run Q O := by
  have first := optionElimWithInput (body := fun (p : ScopedTrial) f => solve (f,p.2))
    (GuardFactor.compile_poly.comp (fst (encPair C V) R)) (const (encOut := O) none)
    (solve_poly.comp ((snd Q C).prod (fst Q C).snd'))
  have stage : ComputableInPolyTime attempt Q O :=
    first.of_enc_eq (fun p => by cases h : GuardFactor.compile p.1 <;> simp [attempt,h])
  have solved := optionElimWithInput (body := fun (_ : ScopedTrial) b => some b) stage
    (GuardWitnessCover.run_poly.comp (fst (encPair C V) R)) ((optionSome B).comp (snd Q B))
  exact solved.of_enc_eq (fun p => by cases h : attempt p <;> simp [run,h])

#print axioms remainder_poly

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain
