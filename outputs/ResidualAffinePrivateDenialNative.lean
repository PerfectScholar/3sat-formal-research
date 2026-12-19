import ResidualAffinePrivateDenialRun
import ResidualAffineDenialHullFeedbackNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.AffinePrivateDenialPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PinSummary.ExteriorScope
open AffineDenialHullFeedback (Agenda Denials)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open AffineSharedElimination.Update (encBook)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev Gs := encList G
private abbrev S := encPair C Gs
private abbrev Fr := encPair Ns Ns
private abbrev W := encPair B Gs
private abbrev Out := encOption B
private abbrev Cat := encPair Ns (encList (encPair N XORSAT.Dense.encRow))

set_option maxRecDepth 24500
set_option maxHeartbeats 5200000

private theorem pivot_poly :
    ComputableInPolyTime (fun p : XORSAT.System × Nat => pivot p.2 p.1) (encPair G N) (encOption E) := by
  let p := fst (encPair G N) E
  let vars := encAffineEquation_vars_polyTime N (snd (encPair G N) E)
  exact findWithInput (test := fun (p : XORSAT.System × Nat) e => e.vars.contains p.2)
    (fst G N) (contains vars p.snd')

private theorem hit_poly : ComputableInPolyTime (fun p : XORSAT.System × Nat => hit p.2 p.1)
    (encPair G N) B :=
  optionIsSome pivot_poly

private theorem touches_poly : ComputableInPolyTime (fun p : Denials × Nat => touches p.2 p.1)
    (encPair Gs N) Gs := by
  let p := fst (encPair Gs N) G
  let query := (snd (encPair Gs N) G).prod p.snd'
  exact filterWithInput (test := fun (p : Denials × Nat) d => hit p.2 d)
    (fst Gs N) (hit_poly.comp query)

private theorem parked_poly : ComputableInPolyTime (fun p : Denials × Nat => parked p.2 p.1)
    (encPair Gs N) Gs := by
  let p := fst (encPair Gs N) G
  let query := (snd (encPair Gs N) G).prod p.snd'
  exact filterWithInput (test := fun (p : Denials × Nat) d => !hit p.2 d)
    (fst Gs N) (bool_not.comp (hit_poly.comp query))

private abbrev M := encPair (encPair Ns N) (encPair (encPair G G) (encPair E E))

private theorem merge_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × ((XORSAT.System × XORSAT.System) ×
      (AffineEquation Nat × AffineEquation Nat)) =>
        merge p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) M G := by
  let config := fst (encPair Ns N) (encPair (encPair G G) (encPair E E))
  let source := snd (encPair Ns N) (encPair (encPair G G) (encPair E E))
  let left := AffineRows.step_poly.comp ((config.fst'.prod source.fst'.fst').prod config.snd')
  let right := AffineRows.step_poly.comp ((config.fst'.prod source.fst'.snd').prod config.snd')
  let boundary := AffineWidthTwo.negate_poly.comp
    (AffineRows.plus_poly.comp (config.fst'.prod source.snd'))
  have body := cons' boundary (listAppend' left right)
  exact body.of_enc_eq (fun _ => by simp only [merge,clash_as_plus,Function.comp_apply]; rfl)

private abbrev Test := (List Nat × Nat) × ((XORSAT.System × XORSAT.System) × Denials)
private abbrev TestEnc := encPair (encPair Ns N) (encPair (encPair G G) Gs)

private def pairOffer (p : Test) : Option Denials :=
  match pivot p.1.2 p.2.1.1,pivot p.1.2 p.2.1.2 with
  | some a,some b => some (merge p.1.1 p.1.2 p.2.1.1 p.2.1.2 a b :: p.2.2)
  | _,_ => none

private theorem pairOffer_poly : ComputableInPolyTime pairOffer TestEnc (encOption Gs) := by
  let input := encPair (encPair Ns N) (encPair (encPair G G) Gs)
  let config := fst (encPair Ns N) (encPair (encPair G G) Gs)
  let rows := snd (encPair Ns N) (encPair (encPair G G) Gs)
  let first := pivot_poly.comp (rows.fst'.fst'.prod config.snd')
  let second := pivot_poly.comp (rows.fst'.snd'.prod config.snd')
  let prior := encPair input E
  let arg := fst prior E
  let data := ((config.comp arg.fst').prod
    ((rows.comp arg.fst').fst'.prod (arg.snd'.prod (snd prior E))))
  let emitted := merge_poly.comp data
  let yes := (optionSome Gs).comp (cons' emitted ((rows.comp arg.fst').snd'))
  let right := optionElimWithInput
    (body := fun (q : Test × AffineEquation Nat) b =>
      some (merge q.1.1.1 q.1.1.2 q.1.2.1.1 q.1.2.1.2 q.2 b :: q.1.2.2))
    (second.comp (fst input E)) (const none) yes
  let left := optionElimWithInput
    (body := fun (q : Test) a =>
      (pivot q.1.2 q.2.1.2).elim none (fun b => some (merge q.1.1 q.1.2 q.2.1.1 q.2.1.2 a b :: q.2.2)))
    first (const none) right
  refine left.of_enc_eq ?_
  intro q
  unfold pairOffer
  dsimp only [Function.comp_apply]
  cases pivot q.1.2 q.2.1.1 <;> cases pivot q.1.2 q.2.1.2 <;> rfl

private abbrev Offer := (Frame × Denials) × Nat
private abbrev OI := encPair (encPair Fr Gs) N
private abbrev OfferData := encPair (encPair Ns N) (encPair Gs Gs)

attribute [local irreducible] merge pivot in
theorem offer_poly : ComputableInPolyTime (fun p : Offer => offer p.1.1.1 p.1.1.2 p.1.2 p.2)
    OI (encOption Gs) := by
  let p := fst (encPair Fr Gs) N
  let v := snd (encPair Fr Gs) N
  let query := p.snd'.prod v
  let groups := (touches_poly.comp query).prod (parked_poly.comp query)
  let data := (p.fst'.fst'.prod v).prod groups
  let portions := snd (encPair Ns N) (encPair Gs Gs)
  let active := portions.fst'
  let rest := portions.snd'
  let counted := (length_list G).comp active
  let first := (headD (encA := G) []).comp active
  let next := (headD (encA := G) []).comp ((ComputableInPolyTime.tail (encA := G) (encL := Gs)).comp active)
  let pair := pairOffer_poly.comp ((fst (encPair Ns N) (encPair Gs Gs)).prod ((first.prod next).prod rest))
  let one := beq counted (const (encOut := encUnary) 1)
  let two := beq counted (const (encOut := encUnary) 2)
  let emit := (one.ite ((optionSome Gs).comp rest) (two.ite pair (const none))).comp data
  let blocked := contains p.fst'.snd' v
  refine (blocked.ite (const none) emit).of_enc_eq ?_
  intro q
  unfold offer pairOffer
  dsimp only [Function.comp_apply]
  by_cases free : q.1.1.2.contains q.2 = true
  · simp only [free,ite_true]
  · simp only [ite_eq_right free]
    cases touches q.2 q.1.2 with
    | nil => simp
    | cons d ds =>
      cases ds with
      | nil => simp
      | cons e ds =>
        cases ds with
        | nil => (simp; rfl)
        | cons r ds => simp

theorem choose_poly : ComputableInPolyTime (fun p : Frame × Denials => choose p.1 p.2)
    (encPair Fr Gs) (encOption Gs) :=
  findSome_poly (offer := fun (p : Frame × Denials) v => offer p.1.1 p.1.2 p.2 v) (fst Fr Gs).fst' offer_poly

theorem tick_poly : ComputableInPolyTime (fun p : Frame × Work => tick p.1 p.2)
    (encPair Fr W) W := by
  let config := fst Fr W
  let current := snd Fr W
  let lookup := choose_poly.comp (config.prod current.snd')
  let stalled := (const (encOut := B) true).prod current.snd'
  let next := (const (encOut := B) false).prod (snd (encPair Fr W) Gs)
  let body := optionElimWithInput (body := fun (_ : Frame × Work) ds => (false,ds)) lookup stalled next
  exact (current.fst'.ite current body).of_enc_eq (fun p => by
    unfold tick
    dsimp only [Function.comp_apply]
    cases p.2.1 <;> cases choose p.1 p.2.2 <;> rfl)

private theorem names_poly : ComputableInPolyTime names Gs Ns :=
  AffineRows.labels_poly.comp (flatten E)

private theorem standard_poly : ComputableInPolyTime (fun p : List Nat × XORSAT.System => standard p.1 p.2)
    (encPair Ns G) G := by
  have pad : ComputableInPolyTime SeedBinary.visible N E :=
    encAffineEquation_mk_polyTime N (cons' id' (cons' id' (const []))) (const false)
  let padded := listAppend' ((map pad).comp (fst Ns G)) (snd Ns G)
  exact AffineRows.normalize_poly.comp ((fst Ns G).prod (Readout.board_poly.comp padded))

theorem normalized_poly : ComputableInPolyTime normalized Gs Gs := by
  let p := fst Gs G
  let data := (names_poly.comp p).prod (snd Gs G)
  let board := mapWithInput (f := fun ds d => standard (names ds) d) (id' (encIn := Gs))
    (standard_poly.comp data)
  exact (AutarkyProfile.dedup_poly G).comp board

private theorem frame_poly : ComputableInPolyTime frame S Fr :=
  (names_poly.comp (snd C Gs)).prod ((CNF.computableInPolyTime_distinctVars N).comp (fst C Gs))

private theorem mass_le_encoded (ds : Denials) : mass ds ≤ (Gs ds).length := by
  induction ds with
  | nil => simp [mass,Gs,encList_nil]
  | cons d ds ih =>
    have head : d.length ≤ (G d).length := length_le_length_encList E d
    change _ ≤ (encList G (d :: ds)).length
    rw [encList_cons,List.length_append,length_frame]
    change mass ds ≤ (encList G ds).length at ih
    rw [show mass (d :: ds) = d.length + mass ds by rfl]
    omega

private def Bounded (s : Agenda) (w : Work) : Prop :=
  Fits (frame s).1 w.2 ∧ mass w.2 ≤ mass (begin s).2 ∧ w.2.length ≤ (begin s).2.length

private theorem list_size (ns : List Nat) {ds : Denials} (fit : Fits ns ds) :
    (Gs ds).length ≤ mass ds * (8 * (Ns ns).length + 10) + ds.length := by
  induction ds with
  | nil => simp [Gs,encList_nil,mass]
  | cons d ds ih =>
    have head : (G d).length ≤ d.length * (4 * (Ns ns).length + 5) :=
      AffineRows.board_size (fit d List.mem_cons_self)
    have tail := ih (fun t ht => fit t (List.mem_cons_of_mem _ ht))
    change (encList G (d::ds)).length ≤ _
    rw [encList_cons,List.length_append,length_frame]
    change (encList G ds).length ≤ mass ds * (8 * (Ns ns).length + 10) + ds.length at tail
    rw [show mass (d :: ds) = d.length + mass ds by rfl,Nat.add_mul,List.length_cons]
    have scale : 2 * (d.length * (4 * (Ns ns).length + 5)) =
        d.length * (8 * (Ns ns).length + 10) := by
      rw [← Nat.mul_assoc,Nat.mul_comm 2 d.length,Nat.mul_assoc]
      congr 1
      omega
    omega

private def stateSize (s : Agenda) : Nat :=
  3 + mass (begin s).2 * (8 * (Ns (frame s).1).length + 10) + (begin s).2.length

private theorem stateSize_poly : PolyBounded (fun s => (S s).length) stateSize := by
  let ds := normalized_poly.comp (snd C Gs)
  have rows := ds.polyBounded_length.mono fun s => mass_le_encoded ((begin s).2)
  have denials := ((length_list G).comp ds).polyBounded
  have scopeLength := (frame_poly.fst').polyBounded_length
  exact ((PolyBounded.const 3).add (rows.mul (((PolyBounded.const 8).mul scopeLength).add (.const 10)))).add denials

theorem trace_poly : ComputableInPolyTime trace S W := by
  let ds := normalized_poly.comp (snd C Gs)
  let start := (const (encOut := B) false).prod ds
  let count := unary_add' ((length_list G).comp ds) (const 1)
  refine (iterateWith_spec frame_poly count start tick_poly (fun s _ w => Bounded s w)
    (fun s => ⟨normalized_fits s.2,le_rfl,le_rfl⟩) ?_ stateSize_poly ?_).1
  · intro s _ w _ fits
    exact ⟨tick_fits fits.1,(tick_mass _ _).trans fits.2.1,(tick_count _ _).trans fits.2.2⟩
  · intro s _ w _ fits
    have nsd := list_size (frame s).1 fits.1
    have maxCount := fits.2.2
    have maxMass := Nat.mul_le_mul_right (8 * (Ns (frame s).1).length + 10) fits.2.1
    change (encPair B Gs w).length ≤ stateSize s
    simp only [length_encPair,encBool_apply,List.length_singleton,stateSize]
    omega

private theorem inspect_poly : ComputableInPolyTime AffineDenialHullFeedback.inspect S Out := by
  let conflict := (GuardImplicationTable.build_poly.comp (fst C Gs)).fst'
  let none := (listIsEmpty' G).comp (snd C Gs)
  exact conflict.ite (const (some false)) (none.ite (const (some true)) (const Option.none))

theorem finish_poly : ComputableInPolyTime finish S Out := by
  let final := AffineDenialHullFeedback.initial_poly.comp trace_poly.snd'
  let cnf := listAppend' (fst C Gs) final.fst'
  exact inspect_poly.comp (cnf.prod final.snd')

theorem decide_poly : ComputableInPolyTime AffinePrivateDenialPair.decide Gs Out := by
  let initial := AffineDenialHullFeedback.trace_poly.snd'
  let action := optionElimWithInput (body := fun (_ : Agenda) b => some b)
    inspect_poly finish_poly ((optionSome B).comp (snd S B))
  refine (action.comp initial).of_enc_eq ?_
  intro ds
  unfold AffinePrivateDenialPair.decide AffineDenialHullFeedback.close
  dsimp only [Function.comp_apply]
  cases AffineDenialHullFeedback.inspect (AffineDenialHullFeedback.trace ds).2 <;> rfl

theorem solve_poly : ComputableInPolyTime (fun p : AffineSharedElimination.Update.Book × CNF Nat => solve p.1 p.2)
    (encPair encBook C) Out := by
  let data := (AffinePreparedDenialTerminal.catalog_poly.comp (fst encBook C)).prod (snd encBook C)
  let branch := AffinePreparedDenialTerminal.covered_poly.ite
    (decide_poly.comp AffinePreparedDenialTerminal.demands_poly) (const none)
  exact branch.comp data

#print axioms offer_poly
#print axioms tick_poly
#print axioms normalized_poly
#print axioms trace_poly
#print axioms finish_poly
#print axioms decide_poly
#print axioms solve_poly

end CanonicalResidual.AffinePrivateDenialPair
