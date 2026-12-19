import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeWhole

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000
set_option maxRecDepth 5100

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encPair N N
private abbrev Ps := encList K
private abbrev Ids := encList N
private abbrev Q := encRequest
private abbrev Pair := encPair Q Ps
private abbrev Insertion := encPair Q (encPair Ps N)
private abbrev TrackCode := encList (encPair (encPair (encOption N) B) (encPair (encOption N) B))

private theorem rowCount_poly : ComputableInPolyTime (fun q : Query => q.2.length) Q U :=
  (length_list TrackCode).comp (snd _ encBank)

theorem insertIfPossible_poly :
    ComputableInPolyTime (fun p : Query × Picks × Nat => insertIfPossible p.1 p.2.1 p.2.2) Insertion Ps := by
  let previous := (snd Q (encPair Ps N)).fst'
  let run := optionElimWithInput (body := fun (_ : Query × Picks × Nat) (out : Picks) => out)
    augment_poly previous (snd Insertion Ps)
  exact run.of_enc_eq (fun p => by cases hit : augment p.1 p.2.1 p.2.2 <;> simp [insertIfPossible,hit])

attribute [local irreducible] ComputableInPolyTime encPair encList insertIfPossible in
private theorem sweep_step_poly :
    ComputableInPolyTime (fun p : (Query × Picks) × Nat => insertIfPossible p.1.1 p.1.2 p.2)
      (encPair Pair U) Ps := by
  let ctx := fst Pair U
  let input : ComputableInPolyTime (fun p : (Query × Picks) × Nat => (p.1.1,p.1.2,p.2))
      (encPair Pair U) Insertion := ctx.fst'.prod (ctx.snd'.prod (unary_to_binary.comp (snd Pair U)))
  exact insertIfPossible_poly.comp input

private theorem sweep_step_bound (q : Query) (ps : Picks) (r : Nat) :
    (Ps (insertIfPossible q ps r)).length ≤ (Ps ps).length + stateBound q := by
  cases hit : augment q ps r with
  | none => simp [insertIfPossible,hit]
  | some out =>
    have cap := tick_bound q (some ps) r
    simp only [tick,Option.bind_some,hit] at cap
    change ((encOption Ps) (some out)).length ≤ _ at cap
    rw [encOption_some,List.length_cons] at cap
    simp only [insertIfPossible,hit,Option.getD_some]
    omega

theorem sweep_poly : ComputableInPolyTime sweep Q Ps := by
  have size : PolyBounded (fun q : Query => (Q q).length) stateBound :=
    (PolyBounded.const 1).add (rowCount_poly.polyBounded.mul
      (((PolyBounded.const 2).mul catalog_poly.polyBounded_length).add (.const 1)))
  have days : ComputableInPolyTime (fun q : Query => List.range q.2.length) Q (encList U) :=
    (unary_range' rowCount_poly).of_enc_eq (fun _ => by simp)
  exact foldlWithInput_of_bounded_growth (encA := U) (encL := encList U) (encB := Ps)
    (list := fun q => List.range q.2.length) (step := insertIfPossible) (growth := stateBound)
    (const []) ⟨days,sweep_step_poly,inferInstance,inferInstance⟩
    ⟨size,fun q ps r _ => sweep_step_bound q ps r⟩

theorem unmatched_poly :
    ComputableInPolyTime (fun p : Query × Picks => unmatched p.1 p.2) Pair Ids := by
  let count := rowCount_poly.comp (fst Q Ps)
  have candidates : ComputableInPolyTime (fun p : Query × Picks => List.range p.1.2.length) Pair Ids :=
    ((map unary_to_binary).comp (unary_range' count)).of_enc_eq (fun _ => by simp)
  let prior := (fst Pair N).snd'
  let used := (map (fst N N)).comp prior
  exact filterWithInput (test := fun (p : Query × Picks) i => !((p.2.map Prod.fst).contains i))
    candidates (bool_not.comp (contains used (snd Pair N)))

attribute [local irreducible] ComputableInPolyTime encPair encList cutBasis sharedBasis in
theorem sharedBasis_poly :
    ComputableInPolyTime (fun p : Query × Picks => sharedBasis p.1 p.2) Pair Ps := by
  let q := fst Q Ps
  let lengthBin := unary_to_binary.comp (rowCount_poly.comp q)
  let input : ComputableInPolyTime (fun p : Query × Picks => (p.1,p.2,p.1.2.length))
      Pair Insertion := q.prod ((snd Q Ps).prod lengthBin)
  have run : ComputableInPolyTime (fun p : Query × Picks => cutBasis p.1 p.2 p.1.2.length) Pair Ps :=
    cutBasis_poly.comp input
  exact run.of_enc_eq (fun _ => by simp only [cutBasis,sharedBasis,oldGraph])

theorem fullCut_poly :
    ComputableInPolyTime (fun p : Query × Picks => fullCut p.1 p.2) Pair Ids := by
  let no := beq unmatched_poly (const (encOut := Ids) [])
  let retained := (map (fst N N)).comp sharedBasis_poly
  let run := no.ite (const []) (listAppend' unmatched_poly retained)
  exact run.of_enc_eq (fun p => by cases got : unmatched p.1 p.2 <;> simp [fullCut,got])

theorem reduceAll_poly : ComputableInPolyTime reduceAll Q Q :=
  restrictRows_poly.comp (id'.prod (fullCut_poly.comp (id'.prod sweep_poly)))

def reduceCNF (f : CNF Nat) : CNF Nat :=
  let q := fromCNF f
  (fullCut q (sweep q)).map fun i => f.getD i []

private theorem fromCNF_reduced (f : CNF Nat) :
    fromCNF (reduceCNF f) = reduceAll (fromCNF f) := by
  simp only [fromCNF,reduceCNF,reduceAll,restrictRows,List.map_map,Function.comp_def,Prod.mk.injEq,true_and]
  apply List.map_congr_left
  intro i _
  exact (List.getD_map f [] (fun c : Clause Nat => c.map literalCell)).symm

theorem reduceCNF_exact (f : CNF Nat) : (reduceCNF f).Satisfiable ↔ f.Satisfiable := by
  rw [← fromCNF_exact (reduceCNF f),fromCNF_reduced,reduceAll_exact,fromCNF_exact]

private theorem raw_background (f : CNF Nat) : XORSAT.Satisfiable (fromCNF f).1 :=
  ⟨fun _ => false,by simp [fromCNF,AffineSystem.Holds]⟩

theorem reduceCNF_clauses (f : CNF Nat) : reduceCNF f ⊆ f := by
  intro c used
  obtain ⟨i,atCut,rfl⟩ := List.mem_map.mp used
  have bound := List.mem_range.mp (fullCut_range (raw_background f) atCut)
  have room : i < f.length := by simpa [fromCNF] using bound
  rw [List.getD_eq_getElem f [] room]
  exact List.getElem_mem room

theorem reduceCNF_no_growth (f : CNF Nat) : (reduceCNF f).length ≤ f.length := by
  have distinct := fullCut_distinct (raw_background f)
  have size := distinct.length_le_of_subset (fullCut_range (raw_background f))
  simpa [reduceCNF,fromCNF] using size

theorem reduceCNF_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ reduceCNF f,c.length ≤ 3 :=
  fun c used => width c (reduceCNF_clauses f used)

theorem reduceCNF_poly : ComputableInPolyTime reduceCNF encCNF encCNF := by
  let q := fromCNF_poly
  let selected := sweep_poly.comp q
  let indices := fullCut_poly.comp (q.prod selected)
  let enc := encList BatchBinary.encRow
  let row := listGetD_binary (encA := BatchBinary.encRow) (encL := enc) [] (fst enc N) (snd enc N)
  exact mapWithInput (f := fun f (i : Nat) => (f : CNF Nat).getD i []) indices row

/-- The first failed insertion discards a disjunction that both later units
    can falsify. The full sweep keeps it in the residual. -/
def prefixTrap : CNF Nat :=
  [[(1,true),(2,true)],[(0,true)],[(0,true)],[(1,false)],[(2,false)]]

theorem prefixTrap_control :
    let q := fromCNF prefixTrap
    extractDeficit q [(1,0),(0,0)] 2 = some ([2,1],[(1,0)]) ∧
      (reduceCNF prefixTrap).length = prefixTrap.length := by decide +kernel

theorem prefixTrap_cannot_delete : ¬ prefixTrap.Satisfiable ∧ CNF.Satisfiable prefixTrap.tail := by
  constructor
  · rintro ⟨a,model⟩
    have first := (CNF.eval_eq_true_iff ..).mp model [(1,true),(2,true)] (by simp [prefixTrap])
    have z := (CNF.eval_eq_true_iff ..).mp model [(1,false)] (by simp [prefixTrap])
    have w := (CNF.eval_eq_true_iff ..).mp model [(2,false)] (by simp [prefixTrap])
    change (a 1 == true || (a 2 == true || false)) = true at first
    change (a 1 == false || false) = true at z
    change (a 2 == false || false) = true at w
    cases hz : a 1 <;> cases hw : a 2 <;> simp [hz,hw] at first z w
  · exact ⟨fun i => i == 0,rfl⟩

theorem sweep_deletes_before_and_after_failure :
    reduceCNF [[(1,true),(2,true)],[(0,true)],[(0,true)],[(3,true),(4,true)]] =
      [[(0,true)],[(0,true)]] := by decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
