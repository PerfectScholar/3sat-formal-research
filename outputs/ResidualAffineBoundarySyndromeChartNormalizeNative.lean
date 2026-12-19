import ResidualAffineBoundarySyndromeChartNormalizeBridge

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem Equations)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope words bit tabulate)

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev W := encPair B (encPair B B)
private abbrev H := encPair (encPair B B) (encPair B B)
private abbrev T := encPair H H
private abbrev Sc := encPair N (encPair N N)
private abbrev Ss := encList Sc
private abbrev V := encPair Sc T
private abbrev Vs := encList V
private abbrev Q := encPair G C
private abbrev Qs := encList Q
private abbrev P := encPair G Qs
private abbrev O := encOption B
private abbrev JV := encPair (encPair G (encPair Sc Sc)) (encPair W W)
private abbrev Query := encPair (encPair G V) Sc
private abbrev Read := encPair Query W
private abbrev Frame := encPair G (encPair Ss V)
private abbrev Aggregate := encPair Vs Sc

theorem joint_poly :
    ComputableInPolyTime (fun p : (Equations × (Scope × Scope)) × (Observation × Observation) =>
      joint p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) JV B := by
  let s := fst (encPair G (encPair Sc Sc)) (encPair W W)
  let w := snd (encPair G (encPair Sc Sc)) (encPair W W)
  let x := pins_poly.comp (s.snd'.fst'.prod w.fst')
  let y := pins_poly.comp (s.snd'.snd'.prod w.snd')
  exact XORSAT.computableInPolyTime_solve.comp (listAppend' (listAppend' x y) s.fst')

private theorem bit_poly :
    ComputableInPolyTime (fun p : ObservationTable × Observation => bit p.1 p.2) (encPair T W) B :=
  of_finite _

attribute [local irreducible] joint in
theorem hit_poly (b : Bool) : ComputableInPolyTime
    (fun p : ((Equations × Entry) × Scope) × Observation => hit b p.1.1.1 p.1.1.2 p.1.2 p.2) Read B := by
  let input := fst Read W
  let v := snd Read W
  let g := input.fst'.fst'
  let s := g.snd'.fst'
  let t := input.fst'.snd'
  let w := input.snd'
  let hasBit := beq (bit_poly.comp (g.snd'.snd'.prod v)) (const b)
  let fits := joint_poly.comp ((g.fst'.prod (s.prod t)).prod (v.prod w))
  exact anyWithInput (test := fun (p : ((Equations × Entry) × Scope) × Observation) u =>
      (bit p.1.1.2.2 u == b) && joint p.1.1.1 p.1.1.2.1 p.1.2 u p.2)
    (const (encOut := encList W) words) (bool_and' hasBit fits)

attribute [local irreducible] hit in
theorem uniform_poly : ComputableInPolyTime
    (fun p : (Equations × Entry) × Scope => uniform p.1.1 p.1.2 p.2) Query B := by
  have both := bool_and' (hit_poly true) (hit_poly false)
  exact allWithInput (test := fun (p : (Equations × Entry) × Scope) w =>
    !(hit true p.1.1 p.1.2 p.2 w && hit false p.1.1 p.1.2 p.2 w))
    (const (encOut := encList W) words) (bool_not.comp both)

private theorem singles_poly : ComputableInPolyTime singles Sc Ss := by
  let a := fst N (encPair N N)
  let rest := snd N (encPair N N)
  let triple {f : Scope → Nat} (h : ComputableInPolyTime f Sc N) := h.prod (h.prod h)
  exact cons' (triple a) (cons' (triple rest.fst') (cons' (triple rest.snd') (const [])))

private theorem pairs_poly : ComputableInPolyTime pairs Sc Ss := by
  let a := fst N (encPair N N)
  let rest := snd N (encPair N N)
  let b := rest.fst'
  let c := rest.snd'
  exact cons' (a.prod (b.prod b)) (cons' (a.prod (c.prod c)) (cons' (b.prod (c.prod c)) (const [])))

theorem catalog_poly : ComputableInPolyTime catalog Q Ss := by
  let s := snd Q Sc
  let one := flatMapWithInput (f := fun (_ : State) t => singles t) scopes_poly (singles_poly.comp s)
  let two := flatMapWithInput (f := fun (_ : State) t => pairs t) scopes_poly (pairs_poly.comp s)
  exact (AutarkyProfile.dedup_poly Sc).comp (listAppend' (listAppend' one two) scopes_poly)

attribute [local irreducible] uniform in
theorem key_poly : ComputableInPolyTime
    (fun p : Equations × (List Scope × Entry) => key p.1 p.2.1 p.2.2) Frame Sc := by
  let p := fst Frame Sc
  let right := snd G (encPair Ss V)
  let test := uniform_poly.comp ((p.fst'.prod p.snd'.snd').prod (snd Frame Sc))
  have find := findWithInput (test := fun (q : Equations × (List Scope × Entry)) t => uniform q.1 q.2.2 t)
    right.fst' test
  exact optionGetDWithInput find right.snd'.fst'

private theorem transportTable_poly : ComputableInPolyTime
    (fun p : (Equations × Entry) × Scope => tabulate (hit true p.1.1 p.1.2 p.2)) Query T := by
  let atWord (w : Observation) := (hit_poly true).comp (id'.prod (const w))
  exact (((atWord (false,false,false)).prod (atWord (false,false,true))).prod
    ((atWord (false,true,false)).prod (atWord (false,true,true)))).prod
    (((atWord (true,false,false)).prod (atWord (true,false,true))).prod
      ((atWord (true,true,false)).prod (atWord (true,true,true))))

attribute [local irreducible] key hit in
theorem reframe_poly : ComputableInPolyTime
    (fun p : Equations × (List Scope × Entry) => reframe p.1 p.2.1 p.2.2) Frame V := by
  let e := (snd G (encPair Ss V)).snd'
  let ready := (((fst G (encPair Ss V)).prod e).prod key_poly)
  let output := (snd (encPair G V) Sc).prod transportTable_poly
  exact (output.comp ready).of_enc_eq (fun p => by simp only [reframe,Function.comp_apply])

attribute [local irreducible] catalog retained reframe in
theorem normalized_poly : ComputableInPolyTime normalized Q Vs := by
  let prep := ((fst G C).prod catalog_poly).prod retained_poly
  let i := encPair (encPair G Ss) Vs
  let p := (fst i V).fst'
  let clauses := mapWithInput (f := fun (q : (Equations × List Scope) × List Entry) e => reframe q.1.1 q.1.2 e)
    (snd (encPair G Ss) Vs) (reframe_poly.comp (p.fst'.prod (p.snd'.prod (snd i V))))
  exact clauses.comp prep

private theorem groupedBit_poly (w : Observation) : ComputableInPolyTime
    (fun p : List Entry × Scope => p.1.any fun e => (e.1 == p.2) && bit e.2 w) Aggregate B := by
  let c := fst Aggregate V
  let e := snd Aggregate V
  let same := beq e.fst' c.snd'
  let yes := bit_poly.comp (e.snd'.prod (const w))
  exact anyWithInput (test := fun (p : List Entry × Scope) (e : Entry) => (e.1 == p.2) && bit e.2 w)
    (fst Vs Sc) (bool_and' same yes)

attribute [local irreducible] bit in
theorem groupAt_poly : ComputableInPolyTime (fun p : List Entry × Scope => groupAt p.1 p.2) Aggregate V := by
  let table := (((groupedBit_poly (false,false,false)).prod (groupedBit_poly (false,false,true))).prod
    ((groupedBit_poly (false,true,false)).prod (groupedBit_poly (false,true,true)))).prod
    (((groupedBit_poly (true,false,false)).prod (groupedBit_poly (true,false,true))).prod
      ((groupedBit_poly (true,true,false)).prod (groupedBit_poly (true,true,true))))
  exact ((snd Vs Sc).prod table).of_enc_eq (fun p => by simp only [groupAt,tabulate])

attribute [local irreducible] groupAt in
theorem merged_poly : ComputableInPolyTime merged Vs Vs := by
  let tags := (AutarkyProfile.dedup_poly Sc).comp (map (fst Sc T))
  exact mapWithInput (f := groupAt) tags groupAt_poly

theorem observations_poly : ComputableInPolyTime observations Q Vs :=
  merged_poly.comp normalized_poly

attribute [local irreducible] observations entryRows Repair.directions in
theorem directions_poly : ComputableInPolyTime directions Q G := by
  let fixed := Repair.directions_poly.comp ((fst G C).prod uncovered_poly)
  let observed := flatMapWithInput (f := fun (_ : State) e => entryRows e) observations_poly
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
  let len := (length_list encEqn).comp (fst G Qs)
  let compare := unary_lt' (len.comp reduce_poly) len
  exact (compare.ite ((inspect_poly cap).comp reduce_poly) (const none)).of_enc_eq
    (fun _ => by simp only [tryPlan,Function.comp_apply,decide_eq_true_eq])

theorem tryDirect_poly (cap : Nat) : ComputableInPolyTime (tryDirect cap) Q O :=
  (tryPlan_poly cap).comp (makePlan_poly.comp trim_poly)

def choose (cap : Nat) (p : CNF Nat × State) : Option Bool :=
  (tryDirect cap p.2).orElse fun _ => Prune.choose cap p

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := choose cap (f,closure f)

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (got : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveCNF choose at got
  cases h : tryDirect cap (closure f) with
  | none =>
    exact Prune.solveCNF_exact (by simpa only [h,Option.orElse_none,Prune.solveCNF] using got)
  | some a =>
    have same : a = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using got
    exact same ▸ ((tryDirect_exact h).trans (closure_sat f))

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (old : Prune.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  unfold solveCNF choose
  cases h : tryDirect cap (closure f) with
  | none => simpa only [h,Option.orElse_none,Prune.solveCNF] using old
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr
      (((tryDirect_exact h).trans (closure_sat f)).trans (Prune.solveCNF_exact old).symm)
    simp [same]

attribute [local irreducible] tryDirect Prune.tryDirect Charts.tryDirect Repair.tryDirect
  Syndrome.choose direct decideClosed closure in
theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O := by
  have older : ComputableInPolyTime (Syndrome.choose cap) (encPair C Q) O := by
    unfold Syndrome.choose
    exact orElse_poly ((direct_poly cap).comp (snd C Q)) decideClosed_poly
  have withRepair := orElse_poly ((Repair.tryDirect_poly cap).comp (snd C Q)) older
  have withCharts : ComputableInPolyTime (Charts.choose cap) (encPair C Q) O :=
    orElse_poly ((Charts.tryDirect_poly cap).comp (snd C Q)) withRepair
  have withPrune : ComputableInPolyTime (Prune.choose cap) (encPair C Q) O :=
    orElse_poly ((Prune.tryDirect_poly cap).comp (snd C Q)) withCharts
  exact (orElse_poly ((tryDirect_poly cap).comp (snd C Q)) withPrune).comp (id'.prod closure_poly)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize
