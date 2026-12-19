
import ResidualPrivateWireContractionSchedule
import ResidualChainPrivateMixedOrientationSolverNative

namespace CanonicalResidual.PrivateWireContraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PropagationRepair (opposite)
open TwoTerminal (localRows outsideRows touches)
open ChainMatching.Resource.PrivateTickets

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev Q := encPair L L
private abbrev X := encPair Q R
private abbrev Y := encPair C Q
private abbrev O := encOption B

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 1400000

private theorem opposite_poly : ComputableInPolyTime (opposite (V := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem names_poly : ComputableInPolyTime names Q (encList N) :=
  cons' (fst L L).fst' (cons' (snd L L).fst' (const []))

private theorem stays_poly : ComputableInPolyTime
    (fun p : (WirePair × Clause Nat) × Literal Nat => (names p.1.1).contains p.2.1)
      (encPair X L) B :=
  contains (names_poly.comp (fst X L).fst') (snd X L).fst'

private theorem internal_poly : ComputableInPolyTime (fun p : WirePair × Clause Nat => internal p.1 p.2) X R :=
  filterWithInput (snd Q R) stays_poly

private theorem exterior_poly : ComputableInPolyTime (fun p : WirePair × Clause Nat => exterior p.1 p.2) X R :=
  filterWithInput (snd Q R) (bool_not.comp stays_poly)

private theorem middle_poly : ComputableInPolyTime (fun p : WirePair × Clause Nat => middle p.1 p.2) X B := by
  let q := fst Q R
  let a := opposite_poly.comp q.fst'
  let b := q.snd'
  exact bool_or' (beq internal_poly (cons' a (cons' b (const []))))
    (beq internal_poly (cons' b (cons' a (const []))))

private theorem incident_poly : ComputableInPolyTime (fun p : CNF Nat × WirePair => incident p.1 p.2) Y C :=
  TwoTerminal.localRows_poly.comp ((fst C Q).prod (names_poly.comp (snd C Q)))

theorem valid_poly : ComputableInPolyTime (fun p : CNF Nat × WirePair => valid p.1 p.2) Y B := by
  let q := snd C Q
  let different := bool_not.comp (beq q.fst'.fst' q.snd'.fst')
  let length3 := beq ((length_list R).comp incident_poly) (const (encOut := U) 3)
  let input := (fst Y R).snd'.prod (snd Y R)
  let skinny := unary_le' ((length_list L).comp (exterior_poly.comp input)) (const 1)
  let short := allWithInput (test := fun (p : CNF Nat × WirePair) r => decide ((exterior p.2 r).length ≤ 1))
    incident_poly skinny
  let left := anyWithInput (test := fun (p : CNF Nat × WirePair) r => internal p.2 r == [p.2.1]) incident_poly
    (beq (internal_poly.comp input) (cons' (fst Y R).snd'.fst' (const [])))
  let center := anyWithInput (test := fun (p : CNF Nat × WirePair) r => middle p.2 r)
    incident_poly (middle_poly.comp input)
  let right := anyWithInput (test := fun (p : CNF Nat × WirePair) r => internal p.2 r == [opposite p.2.2])
    incident_poly
    (beq (internal_poly.comp input) (cons' (opposite_poly.comp (fst Y R).snd'.snd') (const [])))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' different length3) short) left) center) right

private theorem offers_poly : ComputableInPolyTime offers R (encList Q) := by
  let pairs := mapWithInput (f := fun (p : Clause Nat × Literal Nat) b => (opposite p.2,b))
    (fst R L)
    ((opposite_poly.comp (fst (encPair R L) L).snd').prod (snd (encPair R L) L))
  exact flatMapWithInput (f := fun r a => r.map fun b => (opposite a,b)) id' pairs

theorem first_poly : ComputableInPolyTime first C (encOption Q) := by
  let proposals := flatMapWithInput (f := fun (_ : CNF Nat) r => offers r) id'
    (offers_poly.comp (snd C R))
  exact findWithInput (test := valid) proposals valid_poly

theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × WirePair => project p.1 p.2) Y C := by
  let hidden := names_poly.comp (snd C Q)
  let keep := TwoTerminal.outsideRows_poly.comp ((fst C Q).prod hidden)
  let get := exterior_poly.comp ((fst Y R).snd'.prod (snd Y R))
  let output := flatMapWithInput (f := fun (p : CNF Nat × WirePair) r => exterior p.2 r) incident_poly get
  exact listAppend' keep (cons' output (const []))

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := project) first_poly id' project_poly

private theorem flatten_charge (q : WirePair) (rows : CNF Nat) :
    2 * (R (rows.flatMap (exterior q))).length + rows.length ≤ (C rows).length := by
  induction rows with
  | nil => simp [encCNF]
  | cons r tail ih =>
    have less : (R (exterior q r)).length ≤ (R r).length :=
      length_encList_sublist L List.filter_sublist
    change 2 * ((encList L) ((r :: tail).flatMap (exterior q))).length + (r :: tail).length
      ≤ ((encList R) (r :: tail)).length
    simp only [List.flatMap_cons,encList_append,encList_cons,List.length_append,length_frame,List.length_cons]
    change 2 * ((R (exterior q r)).length + (R (tail.flatMap (exterior q))).length) +
      (tail.length + 1) ≤ 2 * (R r).length + 1 + (C tail).length
    omega

theorem project_bits {f : CNF Nat} {q : WirePair} (ready : valid f q = true) :
    (C (project f q)).length ≤ (C f).length := by
  have inductiveCharge := flatten_charge q (incident f q)
  rw [(valid_iff.mp ready).2.1] at inductiveCharge
  have perm : (incident f q ++ outsideRows f (names q)).Perm f :=
    List.filter_append_perm (touches (names q)) f
  have split : (C (incident f q)).length + (C (outsideRows f (names q))).length = (C f).length := by
    change ((encList R) (incident f q)).length + ((encList R) (outsideRows f (names q))).length =
      ((encList R) f).length
    rw [← List.length_append, ← encList_append, length_encList, length_encList]
    exact (perm.map _).sum_eq
  change ((encList R) (outsideRows f (names q) ++ [merged f q])).length ≤ _
  simp only [encList_append,List.length_append,encList_cons,length_frame,encList_nil,List.length_nil,Nat.add_zero]
  change (C (outsideRows f (names q))).length + (2 * (R (merged f q)).length + 1) ≤ (C f).length
  change 2 * (R (merged f q)).length + 3 ≤ (C (incident f q)).length at inductiveCharge
  omega

theorem step_bits (f : CNF Nat) : (C (step f)).length ≤ (C f).length := by
  cases result : first f with
  | none => simp [step,result]
  | some q => simpa only [step,result,Option.elim_some] using project_bits (first_spec result)

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  exact (iterate_spec (length_list R) id' step_poly
    (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl)
    (fun _ _ g _ h => (step_bits g).trans h)
    PolyBounded.self
    (fun _ _ _ _ h => h)).1

def attempt (f : CNF Nat) : Option Bool :=
  (MixedOrientation.readCNF f).elim none
    (fun g => MixedOrientation.finish (prepare (MixedOrientation.compressed g)))

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases read : MixedOrientation.readCNF f with
  | none => simp [attempt,read] at hit
  | some g =>
    have yes : MixedOrientation.finish (prepare (MixedOrientation.normalized f)) = some b := by
      simpa [attempt,MixedOrientation.normalized,read] using hit
    exact (MixedOrientation.finish_exact yes).trans
      ((prepare_sat _).trans (MixedOrientation.normalized_exact read))

theorem attempt_poly : ComputableInPolyTime attempt C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) g =>
    MixedOrientation.finish (prepare (MixedOrientation.compressed g)))
    MixedOrientation.readCNF_poly (const none)
    ((MixedOrientation.finish_poly.comp (prepare_poly.comp MixedOrientation.compressed_poly)).comp (snd C C))

def solve (f : CNF Nat) : Option Bool :=
  (MixedOrientation.solve f).orElse (fun _ => attempt f)

theorem solve_retains {f : CNF Nat} {b : Bool} (before : MixedOrientation.solve f = some b) :
    solve f = some b := by simp [solve,before]

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases old : MixedOrientation.solve f with
  | none => exact attempt_exact (by simpa [solve,old] using hit)
  | some g => exact MixedOrientation.solve_exact (by simpa [solve,old] using hit)

theorem solve_poly : ComputableInPolyTime solve C O := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    MixedOrientation.solve_poly attempt_poly ((optionSome B).comp (snd C B))
  exact run.of_enc_eq (fun f => by cases h : MixedOrientation.solve f <;> simp [solve,h])

#print axioms first_poly
#print axioms project_bits
#print axioms prepare_poly
#print axioms solve_retains
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.PrivateWireContraction
