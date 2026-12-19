import ResidualAffineBoundarySyndromeChartCoverBridge

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope bit equation normals_poly)
open AffineClauseLearning (pin_poly)

set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev C := encCNF
private abbrev W := encPair B (encPair B B)
private abbrev H := encPair (encPair B B) (encPair B B)
private abbrev T := encPair H H
private abbrev Sc := encPair N (encPair N N)
private abbrev V := encPair Sc T
private abbrev Vs := encList V
private abbrev S := encPair Vs Vs
private abbrev Scs := encPair Sc (encPair Sc Sc)
private abbrev Obs := encPair W (encPair W W)
private abbrev Entries := encPair V (encPair V V)
private abbrev Test := encPair G Entries
private abbrev CounterInput := encPair Test Obs
private abbrev SweepInput := encPair G Vs
private abbrev Q := encPair G C
private abbrev Qs := encList Q
private abbrev P := encPair G Qs
private abbrev O := encOption B

theorem pool_poly : ComputableInPolyTime pool Q Vs := by
  let ctx := fst Q Sc
  let s := snd Q Sc
  exact mapWithInput (f := mark) scopes_poly (s.prod (chart_poly.comp (ctx.prod s)))

theorem pins_poly : ComputableInPolyTime (fun p : Scope × Observation => pins p.1 p.2) (encPair Sc W) G := by
  let s := fst Sc W
  let v := snd Sc W
  let x := pin_poly.comp (s.fst'.prod v.fst')
  let y := pin_poly.comp (s.snd'.fst'.prod v.snd'.fst')
  let z := pin_poly.comp (s.snd'.snd'.prod v.snd'.snd')
  exact cons' x (cons' y (cons' z (const [])))

theorem compatible_poly : ComputableInPolyTime
    (fun p : (Equations × (Scope × (Scope × Scope))) × Observations => compatible p.1.1 p.1.2 p.2)
    (encPair (encPair G Scs) Obs) B := by
  let frame := fst (encPair G Scs) Obs
  let u := frame.snd'
  let w := snd (encPair G Scs) Obs
  let x := pins_poly.comp (u.fst'.prod w.fst')
  let y := pins_poly.comp (u.snd'.fst'.prod w.snd'.fst')
  let z := pins_poly.comp (u.snd'.snd'.prod w.snd'.snd')
  exact XORSAT.computableInPolyTime_solve.comp (listAppend' (listAppend' (listAppend' x y) z) frame.fst')

private theorem bit_poly :
    ComputableInPolyTime (fun p : ObservationTable × Observation => bit p.1 p.2) (encPair T W) B :=
  of_finite _

theorem counter_poly : ComputableInPolyTime
    (fun p : (Equations × (Entry × (Entry × Entry))) × Observations =>
      counter p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) CounterInput B := by
  let ctx := fst Test Obs
  let es := ctx.snd'
  let w := snd Test Obs
  let a := bit_poly.comp (es.fst'.snd'.prod w.fst')
  let b := bool_not.comp (bit_poly.comp (es.snd'.fst'.snd'.prod w.snd'.fst'))
  let c := bool_not.comp (bit_poly.comp (es.snd'.snd'.snd'.prod w.snd'.snd'))
  let scopes := es.fst'.fst'.prod (es.snd'.fst'.fst'.prod es.snd'.snd'.fst')
  let d := compatible_poly.comp ((ctx.fst'.prod scopes).prod w)
  exact bool_and' (bool_and' (bool_and' a b) c) d

attribute [local irreducible] counter in
theorem covers_poly : ComputableInPolyTime
    (fun p : Equations × (Entry × (Entry × Entry)) => covers p.1 p.2.1 p.2.2.1 p.2.2.2) Test B := by
  have scan := anyWithInput
    (test := fun (p : Equations × (Entry × (Entry × Entry))) w => counter p.1 p.2.1 p.2.2.1 p.2.2.2 w)
    (const (encOut := encList Obs) candidates) counter_poly
  exact bool_not.comp scan

attribute [local irreducible] covers in
theorem removable_poly : ComputableInPolyTime
    (fun p : Equations × (Entry × List Entry) => removable p.1 p.2.1 p.2.2)
    (encPair G (encPair V Vs)) B := by
  let input := encPair G (encPair V Vs)
  let paired := encPair input V
  let ctx := fst paired V
  let rest := (fst input V).snd'.snd'
  let hit := covers_poly.comp (ctx.fst'.fst'.prod (ctx.fst'.snd'.fst'.prod (ctx.snd'.prod (snd paired V))))
  have right := anyWithInput
    (test := fun (p : (Equations × (Entry × List Entry)) × Entry) r => covers p.1.1 p.1.2.1 p.2 r)
    rest hit
  exact anyWithInput (test := fun (p : Equations × (Entry × List Entry)) l =>
    p.2.2.any fun r => covers p.1 p.2.1 l r) (snd G (encPair V Vs)).snd' right

attribute [local irreducible] removable in
theorem tick_poly : ComputableInPolyTime
    (fun p : (Equations × SweepState) × Entry => tick p.1.1 p.1.2 p.2) (encPair (encPair G S) V) S := by
  let ctx := fst (encPair G S) V
  let current := snd (encPair G S) V
  let before := ctx.snd'.fst'
  let rest := listDropWithInput ctx.snd'.snd' (const 1)
  let can := removable_poly.comp (ctx.fst'.prod (current.prod (listAppend' before rest)))
  exact (can.ite before (cons' current before)).prod rest

attribute [local irreducible] removable in
private theorem tick_growth (F : Equations) (s : SweepState) (c : Entry) :
    (S (tick F s c)).length ≤ (S s).length + (4*(V c).length+2) := by
  have shortened := length_encList_sublist V (List.drop_sublist (i := 1) (l := s.2))
  change (Vs (s.2.drop 1)).length ≤ (Vs s.2).length at shortened
  have pairLength (xs ys : List Entry) :
      (S (xs,ys)).length = 2 * (Vs xs).length + 1 + (Vs ys).length := by
    simp only [S,length_encPair]
  unfold tick
  dsimp only
  split
  · rw [pairLength,pairLength]
    omega
  · rw [pairLength,pairLength]
    change 2 * ((encList V) (c::s.1)).length + 1 + (Vs (s.2.drop 1)).length ≤
      2 * ((encList V) s.1).length + 1 + (Vs s.2).length + (4*(V c).length+2)
    simp only [encList_cons,List.length_append,length_frame]
    omega

attribute [local irreducible] tick sweep in
theorem sweep_poly : ComputableInPolyTime (fun p : Equations × List Entry => sweep p.1 [] p.2) SweepInput Vs := by
  let state := encPair SweepInput S
  let ctx := fst state V
  have update : ComputableInPolyTime (fun p : ((Equations × List Entry) × SweepState) × Entry => tick p.1.1.1 p.1.2 p.2)
      (encPair state V) S := tick_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd state V))
  have program : ComputableInPolyTime (fun p : Equations × List Entry => p.2.foldl (tick p.1) ([],p.2)) SweepInput S := by
    refine foldlWithInput_of_bounded_growth (encA := V) (encL := Vs) (encB := S)
      (list := Prod.snd) (step := fun (p : Equations × List Entry) => tick p.1)
      (growth := fun p => 4 * (SweepInput p).length + 2) ((const ([] : List Entry)).prod (snd G Vs))
      ⟨snd G Vs,update,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 2),?_⟩
    intro p kept c used
    have size : (V c).length ≤ (SweepInput p).length :=
      (length_le_encList_of_mem V used).trans (length_le_encPair_right G Vs p)
    exact (tick_growth p.1 kept c).trans (by omega)
  exact (((listReverse V).comp (fst Vs Vs)).comp program).of_enc_eq
    (fun p => by simp [Function.comp_apply,fold_replays])

theorem retained_poly : ComputableInPolyTime retained Q Vs :=
  sweep_poly.comp ((fst G C).prod pool_poly)

private theorem equation_poly :
    ComputableInPolyTime (fun p : Scope × Observation => equation p.1 p.2) (encPair Sc W) E := by
  let s := fst Sc W
  let mask := snd Sc W
  let empty := const ([] : List Nat) (encIn := encPair Sc W) (encOut := K)
  let x := mask.fst'.ite (cons' s.fst' empty) empty
  let y := mask.snd'.fst'.ite (cons' s.snd'.fst' empty) empty
  let z := mask.snd'.snd'.ite (cons' s.snd'.snd' empty) empty
  exact ((listAppend' (listAppend' x y) z).prod (const false)).of_enc_eq (fun _ => rfl)

theorem entryRows_poly : ComputableInPolyTime entryRows V G :=
  mapWithInput (f := fun (e : Entry) w => equation e.1 w) (normals_poly.comp (snd Sc T))
    (equation_poly.comp ((fst V W).fst'.prod (snd V W)))

attribute [local irreducible] retained entryRows Repair.directions in
theorem directions_poly : ComputableInPolyTime directions Q G := by
  let fixed := Repair.directions_poly.comp ((fst G C).prod uncovered_poly)
  let observed := flatMapWithInput (f := fun (_ : State) e => entryRows e) retained_poly
    (entryRows_poly.comp (snd Q V))
  exact listAppend' fixed observed

theorem family_poly : ComputableInPolyTime family Qs G :=
  flatMapWithInput (f := fun (_ : List State) p => directions p) id' (directions_poly.comp (snd Qs Q))

attribute [local irreducible] family relax AffineRelativeBasis.select mergeBoards in
theorem reduce_poly : ComputableInPolyTime reduce P P := by
  let localStates := snd G Qs
  let relaxed := Repair.relax_poly.comp ((fst G Qs).prod (family_poly.comp localStates))
  exact (AffineRelativeBasis.select_poly.comp ((mergeBoards_poly.comp localStates).prod relaxed)).prod localStates

attribute [local irreducible] reduce inspect in
theorem tryPlan_poly (cap : Nat) : ComputableInPolyTime (tryPlan cap) P O := by
  let len := (length_list E).comp (fst G Qs)
  let compare := unary_lt' (len.comp reduce_poly) len
  exact (compare.ite ((inspect_poly cap).comp reduce_poly) (const none)).of_enc_eq
    (fun _ => by simp only [tryPlan,Function.comp_apply,decide_eq_true_eq])

theorem tryDirect_poly (cap : Nat) : ComputableInPolyTime (tryDirect cap) Q O :=
  (tryPlan_poly cap).comp (makePlan_poly.comp trim_poly)

def choose (cap : Nat) (p : CNF Nat × State) : Option Bool :=
  (tryDirect cap p.2).orElse fun _ => Charts.choose cap p

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := choose cap (f,closure f)

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (got : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveCNF choose at got
  cases h : tryDirect cap (closure f) with
  | none =>
    exact Charts.solveCNF_exact (by simpa only [h,Option.orElse_none,Charts.solveCNF] using got)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using got
    exact same ▸ ((tryDirect_exact h).trans (closure_sat f))

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (old : Charts.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  unfold solveCNF choose
  cases h : tryDirect cap (closure f) with
  | none => simpa only [h,Option.orElse_none,Charts.solveCNF] using old
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr
      (((tryDirect_exact h).trans (closure_sat f)).trans (Charts.solveCNF_exact old).symm)
    simp [same]

attribute [local irreducible] tryDirect Charts.tryDirect Repair.tryDirect Syndrome.choose
  direct decideClosed closure in
theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O := by
  have older : ComputableInPolyTime (Syndrome.choose cap) (encPair C Q) O := by
    unfold Syndrome.choose
    exact orElse_poly ((direct_poly cap).comp (snd C Q)) decideClosed_poly
  have withRepair := orElse_poly ((Repair.tryDirect_poly cap).comp (snd C Q)) older
  have withCharts : ComputableInPolyTime (Charts.choose cap) (encPair C Q) O :=
    orElse_poly ((Charts.tryDirect_poly cap).comp (snd C Q)) withRepair
  exact (orElse_poly ((tryDirect_poly cap).comp (snd C Q)) withCharts).comp (id'.prod closure_poly)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune
