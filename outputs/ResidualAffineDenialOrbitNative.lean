import ResidualAffineDenialOrbitSweep
import ResidualAffineCoverMultiplicityNative
import ResidualAffineCoverPhaseBudgetNative
import ResidualAffinePrivateDenialNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem encNames)
open AffineCoverLeaf (Query Denials strip)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 4700000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev E := encEqn
private abbrev Ns := encNames
private abbrev D := encList G
private abbrev B := encBool
private abbrev N := encNat
private abbrev P := encPair Ns G
private abbrev W := encPair B D
private abbrev Q := encPair G D
private abbrev O := encOption D
private abbrev A := BatchBinary.encRow
private abbrev K := encPair P D
private abbrev J := encPair G G

private theorem rowWith_poly : ComputableInPolyTime
    (fun p : Bool × Eqn => rowWith p.1 p.2) (encPair B E) E :=
  encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N (snd B E)) (fst B E)

private theorem zeroRows_poly : ComputableInPolyTime zeroRows G G :=
  map (rowWith_poly.comp ((const false).prod id'))

private theorem requestedRows_poly : ComputableInPolyTime
    (fun p : Equations × (Eqn × Eqn) => rowWith true p.2.1 :: rowWith true p.2.2 :: zeroRows p.1)
    (encPair G (encPair E E)) G := by
  let p := id' (encIn := encPair G (encPair E E))
  let yes := fun {α : Type} {code : α ↪ List Bool} {f : α → Eqn} (r : ComputableInPolyTime f code E) =>
    rowWith_poly.comp ((const true).prod r)
  exact cons' (yes p.snd'.fst') (cons' (yes p.snd'.snd') (zeroRows_poly.comp p.fst'))

private theorem direction_poly : ComputableInPolyTime
    (fun p : Equations × Eqn => direction p.1 p.2) (encPair G E) B :=
  XORSAT.computableInPolyTime_solve.comp
    (cons' (rowWith_poly.comp ((const true).prod (snd G E))) (zeroRows_poly.comp (fst G E)))

private theorem pivot_poly : ComputableInPolyTime
    (fun p : Equations × Equations => pivot p.1 p.2) J (encOption E) :=
  findWithInput (test := fun (p : Equations × Equations) r => direction p.1 r) (snd G G)
    (direction_poly.comp ((fst J E).fst'.prod (snd J E)))

private theorem kernel_poly : ComputableInPolyTime
    (fun p : Plan × Denials => kernel p.1 p.2) K G :=
  listAppend' (fst P D).snd' ((flatten E).comp (snd P D))

private theorem recover_poly : ComputableInPolyTime
    (fun p : List Nat × Equations => recover p.1 p.2) P (encOption A) := by
  let entry := (snd Ns G).prod (const (encOut := encIntBin) (1 : Int))
  let table := cons' entry (const (encOut := encTable) [])
  exact Nonnegative.witness_poly.comp ((table.prod (const (encOut := G) [])).prod (fst Ns G))

private theorem reading_poly : ComputableInPolyTime
    (fun p : Pins × Eqn => reading (read p.1) p.2) (encPair A E) B := by
  let ctx := fst (encPair A E) N
  let v := snd (encPair A E) N
  let vars := encAffineEquation_vars_polyTime N (snd A E)
  have bits := mapToBitsWithInput (f := fun (p : Pins × Eqn) v => read p.1 v) vars
    (read_poly.comp (ctx.fst'.prod v))
  exact XORSAT.computableInPolyTime_sum.comp bits

private abbrev DirectionConfig := List Nat × Pins
private abbrev C := encPair Ns A
private abbrev Z := encPair C E

private theorem clear_poly : ComputableInPolyTime
    (fun p : (DirectionConfig × Eqn) × Eqn => clear p.1.1.1 (read p.1.1.2) p.1.2 p.2)
    (encPair Z E) E := by
  let p := id' (encIn := encPair Z E)
  let eps := reading_poly.comp (p.fst'.fst'.snd'.prod p.snd')
  exact eps.ite (AffineRows.plus_poly.comp (p.fst'.fst'.fst'.prod (p.snd'.prod p.fst'.snd'))) p.snd'

private theorem projected_poly : ComputableInPolyTime
    (fun p : (DirectionConfig × Eqn) × Equations => projected p.1.1.1 (read p.1.1.2) p.1.2 p.2)
    (encPair Z G) G := by
  let p := id' (encIn := encPair (encPair Z G) E)
  let rows := mapWithInput (f := fun (d : (DirectionConfig × Eqn) × Equations) e =>
      clear d.1.1.1 (read d.1.1.2) d.1.2 e) (snd Z G)
    (clear_poly.comp (p.fst'.fst'.prod p.snd'))
  have keep : ComputableInPolyTime AffineRows.nontrivial E B :=
    bool_or' (bool_not.comp ((listIsEmpty' N).comp (encAffineEquation_vars_polyTime N id')))
      (encAffineEquation_rhs_polyTime N id')
  exact (AutarkyProfile.dedup_poly E).comp ((filter keep).comp rows)

private abbrev MergeInput := DirectionConfig × ((Equations × Equations) × (Eqn × Eqn))
private abbrev MergeCode := encPair C (encPair J (encPair E E))

private theorem merge_poly : ComputableInPolyTime
    (fun p : MergeInput => merge p.1.1 (read p.1.2) p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
    MergeCode G := by
  let p := id' (encIn := MergeCode)
  let left := projected_poly.comp ((p.fst'.prod p.snd'.snd'.fst').prod p.snd'.fst'.fst')
  let right := projected_poly.comp ((p.fst'.prod p.snd'.snd'.snd').prod p.snd'.fst'.snd')
  let edge := AffineWidthTwo.negate_poly.comp (AffineRows.plus_poly.comp (p.fst'.fst'.prod p.snd'.snd'))
  exact (cons' edge (listAppend' left right)).of_enc_eq
    (fun x => by simp only [merge,AffinePrivateDenialPair.clash_as_plus,Function.comp_apply]; rfl)

attribute [local irreducible] pivot kernel in
theorem trySingle_poly : ComputableInPolyTime
    (fun p : (Plan × Denials) × Equations => trySingle p.1.1 p.1.2 p.2) (encPair K G) O := by
  let p := id' (encIn := encPair K G)
  let rest := AffineCoverLeaf.strip_poly.comp (p.fst'.snd'.prod p.snd')
  let keep := kernel_poly.comp (p.fst'.fst'.prod rest)
  exact (optionIsSome (pivot_poly.comp (keep.prod p.snd'))).ite ((optionSome D).comp rest) (const none)

private abbrev PairInput := (Plan × Denials) × (Equations × Equations)
private abbrev PairCode := encPair K J
private abbrev PairFirst := PairInput × Eqn
private abbrev PairFirstCode := encPair PairCode E
private abbrev PairBoth := PairFirst × Eqn
private abbrev PairBothCode := encPair PairFirstCode E

private def pairRest (p : PairInput) : Denials := strip (strip p.1.2 p.2.1) p.2.2
private def pairFixed (p : PairInput) : Equations := kernel p.1.1 (pairRest p)

private theorem pairRest_poly : ComputableInPolyTime pairRest PairCode D := by
  let p := id' (encIn := PairCode)
  exact AffineCoverLeaf.strip_poly.comp
    ((AffineCoverLeaf.strip_poly.comp (p.fst'.snd'.prod p.snd'.fst')).prod p.snd'.snd')

private theorem pairFixed_poly : ComputableInPolyTime pairFixed PairCode G :=
  kernel_poly.comp ((fst K J).fst'.prod pairRest_poly)

private def emit (p : PairBoth) (w : Pins) : Denials :=
  merge p.1.1.1.1.1 (read w) p.1.1.2.1 p.1.1.2.2 p.1.2 p.2 :: pairRest p.1.1

private theorem emit_poly : ComputableInPolyTime
    (fun p : PairBoth × Pins => emit p.1 p.2) (encPair PairBothCode A) D := by
  let p := id' (encIn := encPair PairBothCode A)
  let original := p.fst'.fst'.fst'
  let data := (original.fst'.fst'.fst'.prod p.snd').prod
    (original.snd'.prod (p.fst'.fst'.snd'.prod p.fst'.snd'))
  exact cons' (merge_poly.comp data) (pairRest_poly.comp original)

private def finishPair (p : PairBoth) : Option Denials :=
  (recover p.1.1.1.1.1
    (rowWith true p.1.2 :: rowWith true p.2 :: zeroRows (pairFixed p.1.1))).map (emit p)

private theorem finishPair_poly : ComputableInPolyTime finishPair PairBothCode O := by
  let p := id' (encIn := PairBothCode)
  let original := p.fst'.fst'
  let rows := requestedRows_poly.comp ((pairFixed_poly.comp original).prod (p.fst'.snd'.prod p.snd'))
  let w := recover_poly.comp (original.fst'.fst'.fst'.prod rows)
  refine (optionElimWithInput (body := fun p w => some (emit p w))
    w (const none) ((optionSome D).comp emit_poly)).of_enc_eq ?_
  intro q
  apply congrArg O
  dsimp only [Function.comp_apply,finishPair]
  cases recover q.1.1.1.1.1 (rowWith true q.1.2 :: rowWith true q.2 :: zeroRows (pairFixed q.1.1)) <;> rfl

private def secondPair (p : PairFirst) : Option Denials :=
  (pivot (pairFixed p.1) p.1.2.2).bind fun y => finishPair (p,y)

private theorem secondPair_poly : ComputableInPolyTime secondPair PairFirstCode O := by
  let p := fst PairCode E
  let y := pivot_poly.comp ((pairFixed_poly.comp p).prod p.snd'.snd')
  refine (optionElimWithInput (body := fun p y => finishPair (p,y))
    y (const none) finishPair_poly).of_enc_eq ?_
  intro q
  dsimp only [Function.comp_apply,secondPair]
  cases pivot (pairFixed q.1) q.1.2.2 <;> rfl

attribute [local irreducible] pivot in
theorem tryPair_poly : ComputableInPolyTime
    (fun p : PairInput => tryPair p.1.1 p.1.2 p.2.1 p.2.2) PairCode O := by
  let p := id' (encIn := PairCode)
  let x := pivot_poly.comp (pairFixed_poly.prod p.snd'.fst')
  let test := beq p.snd'.fst' p.snd'.snd'
  let body := optionElimWithInput (body := fun p x => secondPair (p,x)) x (const none) secondPair_poly
  exact (test.ite (const none) body).of_enc_eq (fun q => by
    dsimp only [Function.comp_apply,tryPair]
    split
    · rfl
    · apply congrArg O
      let fixed := pairFixed q
      change ((pivot fixed q.2.1).bind fun x =>
        (pivot fixed q.2.2).bind fun y => finishPair ((q,x),y)) =
          (pivot fixed q.2.1).elim none (fun x => secondPair (q,x))
      cases pivot fixed q.2.1 <;> rfl)

theorem pick_poly : ComputableInPolyTime (fun p : Plan × Denials => pick p.1 p.2) K O := by
  let single := findSome_poly (offer := fun (p : Plan × Denials) d => trySingle p.1 p.2 d)
    (snd P D) trySingle_poly
  let pairs := findSome_poly (offer := fun (p : Plan × Denials) (d,e) => tryPair p.1 p.2 d e)
    (AffineCoverMultiplicity.pairs_poly.comp (snd P D)) tryPair_poly
  refine (optionElimWithInput (body := fun (_ : Plan × Denials) ds => some ds)
    single pairs ((optionSome D).comp (snd K D))).of_enc_eq ?_
  intro p
  dsimp only [Function.comp_apply,pick]
  cases p.2.findSome? (trySingle p.1 p.2) <;> rfl

private theorem tick_poly : ComputableInPolyTime (fun p : Plan × State => tick p.1 p.2) (encPair P W) W := by
  let p := id' (encIn := encPair P W)
  let lookup := pick_poly.comp (p.fst'.prod p.snd'.snd')
  let stopped := (const (encOut := B) true).prod p.snd'.snd'
  let next := (const (encOut := B) false).prod (snd (encPair P W) D)
  let body := optionElimWithInput (body := fun (_ : Plan × State) ds => (false,ds)) lookup stopped next
  exact (p.snd'.fst'.ite p.snd' body).of_enc_eq (fun p => by
    unfold tick
    dsimp only [Function.comp_apply]
    cases p.2.1 <;> cases pick p.1 p.2.2 <;> rfl)

private theorem scope_poly : ComputableInPolyTime scope Q Ns :=
  AffineRows.labels_poly.comp (listAppend' (fst G D) ((flatten E).comp (snd G D)))

private theorem plan_poly : ComputableInPolyTime plan Q P :=
  scope_poly.prod (fst G D)

private theorem start_poly : ComputableInPolyTime start Q W := by
  let d := mapWithInput (f := fun (q : Query) e => AffineRows.normalize (scope q) e) (snd G D)
    (AffineRows.normalize_poly.comp ((scope_poly.comp (fst Q G)).prod (snd Q G)))
  exact (const (encOut := B) false).prod d

private theorem mass_le_encoded (ds : Denials) : ds.flatten.length ≤ (D ds).length := by
  induction ds with
  | nil => simp [D,encList_nil]
  | cons d ds ih =>
    have head : d.length ≤ (G d).length := length_le_length_encList E d
    change _ ≤ (encList G (d :: ds)).length
    rw [encList_cons,List.length_append,length_frame,List.flatten_cons,List.length_append]
    change ds.flatten.length ≤ (encList G ds).length at ih
    omega

private def Bounded (q : Query) (w : State) : Prop :=
  Fits (plan q).1 w.2 ∧ w.2.flatten.length ≤ (start q).2.flatten.length ∧ w.2.length ≤ q.2.length

private theorem list_size (ns : List Nat) {ds : Denials} (fit : Fits ns ds) :
    (D ds).length ≤ ds.flatten.length * (8 * (Ns ns).length + 10) + ds.length := by
  induction ds with
  | nil => simp [D,encList_nil]
  | cons d ds ih =>
    have head : (G d).length ≤ d.length * (4 * (Ns ns).length + 5) :=
      AffineRows.board_size (fit d List.mem_cons_self)
    have tail := ih (fun t ht => fit t (List.mem_cons_of_mem _ ht))
    change (encList G (d::ds)).length ≤ _
    rw [encList_cons,List.length_append,length_frame,List.flatten_cons,List.length_append,
      Nat.add_mul,List.length_cons]
    change (encList G ds).length ≤ _ at tail
    have scale : 2 * (d.length * (4 * (Ns ns).length + 5)) =
        d.length * (8 * (Ns ns).length + 10) := by
      rw [← Nat.mul_assoc,Nat.mul_comm 2 d.length,Nat.mul_assoc]
      congr 1
      omega
    omega

private def stateSize (q : Query) : Nat :=
  3 + (start q).2.flatten.length * (8 * (Ns (plan q).1).length + 10) + q.2.length

private theorem stateSize_poly : PolyBounded (fun q => (Q q).length) stateSize := by
  have rows := start_poly.snd'.polyBounded_length.mono fun q => mass_le_encoded (start q).2
  have denials := ((length_list G).comp (snd G D)).polyBounded
  have scopeLength := plan_poly.fst'.polyBounded_length
  exact ((PolyBounded.const 3).add (rows.mul (((PolyBounded.const 8).mul scopeLength).add (.const 10)))).add denials

theorem trace_poly : ComputableInPolyTime trace Q W := by
  let count := unary_add' ((length_list G).comp (snd G D)) (const 1)
  refine (iterateWith_spec plan_poly count start_poly tick_poly (fun q _ w => Bounded q w)
    (fun q => ⟨start_fits q,le_rfl,(start_count q).le⟩) ?_ stateSize_poly ?_).1
  · intro q _ w _ inv
    have bound := tick_bounds (plan_local q) inv.1
    exact ⟨tick_fits inv.1,bound.2.trans inv.2.1,bound.1.trans inv.2.2⟩
  · intro q _ w _ inv
    have stated := list_size (plan q).1 inv.1
    have count := inv.2.2
    have mass := Nat.mul_le_mul_right (8 * (Ns (plan q).1).length + 10) inv.2.1
    change (encPair B D w).length ≤ stateSize q
    simp only [length_encPair,encBool_apply,List.length_singleton,stateSize]
    omega

theorem reduced_poly : ComputableInPolyTime reduced Q Q := (fst G D).prod trace_poly.snd'

def run (q : Query) : Option Bool :=
  let compact := reduced q
  (AffineCoverMultiplicity.run compact).orElse fun _ => AffineCoverPhaseBudget.run compact

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) :
    b = true ↔ AffineCoverLeaf.SAT q := by
  have localExact : b = true ↔ AffineCoverLeaf.SAT (reduced q) := by
    cases fast : AffineCoverMultiplicity.run (reduced q) with
    | none => exact AffineCoverPhaseBudget.run_exact (by simpa only [run,fast,Option.orElse_none] using hit)
    | some found => exact AffineCoverMultiplicity.run_exact (by simpa only [run,fast,Option.orElse_some] using hit)
  exact localExact.trans (reduced_exact q)

theorem run_poly : ComputableInPolyTime run Q (encOption B) := by
  let fallback := optionElimWithInput (body := fun (_ : Query) b => some b)
    AffineCoverMultiplicity.run_poly AffineCoverPhaseBudget.run_poly ((optionSome B).comp (snd Q B))
  refine (fallback.comp reduced_poly).of_enc_eq ?_
  intro q
  dsimp only [Function.comp_apply,run]
  cases AffineCoverMultiplicity.run (reduced q) <;> rfl

#print axioms run_exact
#print axioms run_poly

#print axioms trySingle_poly
#print axioms tryPair_poly
#print axioms pick_poly
#print axioms trace_poly
#print axioms reduced_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit
