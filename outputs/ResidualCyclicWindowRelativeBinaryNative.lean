import ResidualCyclicWindowRelativeBinary
import ResidualCyclicWindowProjectedAffineNative
import ResidualAffineBinaryAbsorptionNative
import ResidualConsequenceClosureNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ScopeConsistency (Tables Word)
open SameScopeTrim (Table words value value_poly)
open SameScopeTrim.BinaryClosure (wordFits wordFits_poly)
open ScopeAffineFeedback (projectFor projectFor_poly testWord testWord_poly)
open ScopeAffineSamples (visible)
open PhaseJoin.AffineRows (encSystem)
open ConsequenceClosure (signedNames shortWords_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev T := encPair Ns Ws
private abbrev Ts := encList T
private abbrev G := encSystem
private abbrev O := encOption B
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev F := encCNF
private abbrev I := encPair Ns (encPair Ws F)
private abbrev P := encList I

private theorem catalog_poly : ComputableInPolyTime catalog Ns F := by
  let n := snd Ns N
  have alphabet : ComputableInPolyTime signedNames Ns R :=
    flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
      (cons' (n.prod (const false)) (cons' (n.prod (const true)) (const [])))
  exact (shortWords_poly L 2).comp alphabet

private abbrev TWord := encPair Ns W

private theorem evalWord_poly :
    ComputableInPolyTime (fun q : (List Nat × Word) × Clause Nat => q.2.eval (value q.1.1 q.1.2))
      (encPair TWord R) B := by
  let base := encPair TWord R
  let top := (fst base N).fst'
  let read := value_poly.comp ((top.fst'.prod top.snd').prod (snd base N))
  exact Clause.computableInPolyTime_eval (encV := N)
    (σ := fun q : (List Nat × Word) × Clause Nat => value q.1.1 q.1.2) (snd TWord R) read

private abbrev X := encPair Ns (encPair Ws (encPair Ws R))

attribute [local irreducible] value in
private theorem candidate_poly :
    ComputableInPolyTime
      (fun p : List Nat × (List Word × (List Word × Clause Nat)) =>
        candidate p.1 p.2.1 p.2.2.1 p.2.2.2) X B := by
  let x := fst X W
  let bit := evalWord_poly.comp ((x.fst'.prod (snd X W)).prod x.snd'.snd'.snd')
  exact bool_and'
    (allWithInput (test := fun (q : List Nat × (List Word × (List Word × Clause Nat))) w =>
      q.2.2.2.eval (value q.1 w)) (snd Ns (encPair Ws (encPair Ws R))).fst' bit)
    (anyWithInput (test := fun (q : List Nat × (List Word × (List Word × Clause Nat))) w =>
      !q.2.2.2.eval (value q.1 w)) (snd Ns (encPair Ws (encPair Ws R))).snd'.fst' (bool_not.comp bit))

attribute [local irreducible] wordFits candidate in
private theorem inspect_poly : ComputableInPolyTime (fun p : Table × List Word => inspect p.1 p.2)
    (encPair T Ws) I := by
  let job := encPair T Ws
  let tested := wordFits_poly.comp ((fst job W).fst'.prod (snd job W))
  let yes := filterWithInput (test := fun (q : Table × List Word) w => wordFits q.1 w) (snd T Ws) tested
  let no := filterWithInput (test := fun (q : Table × List Word) w => !wordFits q.1 w)
    (snd T Ws) (bool_not.comp tested)
  let n := (fst T Ws).fst'
  let prep := n.prod (yes.prod no)
  let data := encPair Ns (encPair Ws Ws)
  let packed := fst data R
  let row := snd data R
  let allowed := candidate_poly.comp
    (packed.fst'.prod (packed.snd'.fst'.prod (packed.snd'.snd'.prod row)))
  let clauses := filterWithInput (test := fun (p : List Nat × (List Word × List Word)) r =>
    candidate p.1 p.2.1 p.2.2 r) (catalog_poly.comp (fst Ns (encPair Ws Ws))) allowed
  exact ((fst Ns (encPair Ws Ws)).prod ((snd Ns (encPair Ws Ws)).snd'.prod clauses)).comp prep

attribute [local irreducible] projectFor testWord in
private theorem feasible_poly : ComputableInPolyTime (fun q : XORSAT.System × Table => feasible q.1 q.2)
    (encPair G T) Ws :=
  (filterWithInput (test := fun (q : XORSAT.System × Table) w => testWord q.1 q.2 w) (const words)
    testWord_poly).comp (projectFor_poly.prod (snd G T))

attribute [local irreducible] feasible inspect in
theorem prepare_poly : ComputableInPolyTime (fun q : XORSAT.System × Tables => prepare q.1 q.2)
    (encPair G Ts) P := by
  let job := encPair G Ts
  let t := snd job T
  let w := feasible_poly.comp ((fst job T).fst'.prod t)
  exact mapWithInput (f := fun (p : XORSAT.System × Tables) t => inspect t (feasible p.1 t))
    (snd G Ts) (inspect_poly.comp (t.prod w))

private theorem uses_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => uses p.1 p.2)
    (encPair Ns R) B := by
  let e := encPair Ns R
  have test : ComputableInPolyTime (fun p : (List Nat × Clause Nat) × Literal Nat =>
      p.1.1.contains p.2.1) (encPair e L) B :=
    contains (fst e L).fst' (snd e L).fst'
  exact allWithInput (test := fun (q : List Nat × Clause Nat) (l : Literal Nat) => q.1.contains l.1)
    (snd Ns R) test

private theorem localRows_poly :
    ComputableInPolyTime (fun q : List Nat × Item => localRows q.1 q.2) (encPair Ns I) F := by
  let job := encPair Ns I
  let test := uses_poly.comp ((fst job R).fst'.prod (snd job R))
  exact filterWithInput (test := fun (q : List Nat × Item) r => uses q.1 r) (snd Ns I).snd'.snd' test

private theorem detects_poly :
    ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Word =>
      p.1.2.any fun r => !r.eval (value p.1.1 p.2)) (encPair (encPair Ns F) W) B := by
  let base := encPair Ns F
  let top := fst (encPair base W) R
  have read : ComputableInPolyTime (fun p : ((List Nat × CNF Nat) × Word) × Clause Nat =>
      p.2.eval (value p.1.1.1 p.1.2)) (encPair (encPair base W) R) B :=
    evalWord_poly.comp ((top.fst'.fst'.prod top.snd').prod (snd (encPair base W) R))
  have miss : ComputableInPolyTime (fun p : ((List Nat × CNF Nat) × Word) × Clause Nat =>
      !(p.2.eval (value p.1.1.1 p.1.2))) (encPair (encPair base W) R) B := bool_not.comp read
  exact anyWithInput (encIn := encPair base W) (encA := R)
    (test := fun (p : (List Nat × CNF Nat) × Word) (r : Clause Nat) => !(r.eval (value p.1.1 p.2)))
    (fst base W).snd' miss

attribute [local irreducible] localRows in
private theorem checked_poly :
    ComputableInPolyTime (fun q : List Nat × Item => checked q.1 q.2) (encPair Ns I) B := by
  let data := encPair (encPair Ns F) Ws
  let top := fst data W
  let test := detects_poly.comp (top.fst'.prod (snd data W))
  let all := allWithInput (test := fun (p : (List Nat × CNF Nat) × List Word) w =>
    p.1.2.any fun r => !r.eval (value p.1.1 w)) (snd (encPair Ns F) Ws) test
  let i := snd Ns I
  exact all.comp ((i.fst'.prod localRows_poly).prod i.snd'.fst')

attribute [local irreducible] checked localRows in
theorem check_poly : ComputableInPolyTime (fun q : Plan × List Nat => check q.1 q.2) (encPair P Ns) B := by
  let job := encPair P Ns
  exact allWithInput (test := fun (q : Plan × List Nat) i => checked q.2 i)
    (fst P Ns) (checked_poly.comp ((fst job I).snd'.prod (snd job I)))

attribute [local irreducible] localRows in
theorem emit_poly : ComputableInPolyTime (fun q : Plan × List Nat => emit q.1 q.2) (encPair P Ns) F := by
  let job := encPair P Ns
  exact flatMapWithInput (f := fun (q : Plan × List Nat) i => localRows q.2 i)
    (fst P Ns) (localRows_poly.comp ((fst job I).snd'.prod (snd job I)))

theorem erase_poly : ComputableInPolyTime (fun q : List Nat × Nat => eraseName q.1 q.2)
    (encPair Ns N) Ns := by
  let job := encPair Ns N
  let different := bool_not.comp (beq (snd job N) (fst job N).snd')
  exact filterWithInput (test := fun (q : List Nat × Nat) v => v != q.2) (fst Ns N) different

attribute [local irreducible] eraseName check in
theorem foldStep_poly : ComputableInPolyTime
    (fun p : ((Plan × List Nat) × List Nat) × Nat => pick p.1.1.1 p.1.2 p.2)
    (encPair (encPair (encPair P Ns) Ns) N) Ns := by
  let ctx := encPair P Ns
  let b := fst (encPair ctx Ns) N
  let trial := erase_poly.comp (b.snd'.prod (snd (encPair ctx Ns) N))
  let pack := (b.fst'.fst'.prod trial).prod b.snd'
  let pair := encPair P Ns
  let q := fst pair Ns
  have use : ComputableInPolyTime (fun p : (Plan × List Nat) × List Nat =>
      if check p.1.1 p.1.2 then p.1.2 else p.2) (encPair pair Ns) Ns :=
    (check_poly.comp q).ite q.snd' (snd pair Ns)
  exact use.comp pack

attribute [local irreducible] pick in
theorem support_poly : ComputableInPolyTime (fun q : Plan × List Nat => support q.1 q.2) (encPair P Ns) Ns := by
  have bound : ∀ (q : Plan × List Nat) keep v, v ∈ q.2 →
      (Ns (pick q.1 keep v)).length ≤ (Ns keep).length + 0 :=
    fun q keep v _ => length_encList_sublist N (pick_sublist q.1 keep v)
  exact foldlWithInput_of_bounded_growth (step := fun q => pick q.1)
    (snd P Ns) ⟨snd P Ns,foldStep_poly,inferInstance,inferInstance⟩ ⟨.const 0,bound⟩

theorem labels_poly : ComputableInPolyTime labels Ts Ns :=
  (AutarkyProfile.dedup_poly N).comp
    (flatMapWithInput (f := fun (_ : Tables) (t : Table) => t.1) id' (snd Ts T).fst')

theorem visible_poly : ComputableInPolyTime visible N N := binary_mul' (const 2) id'

attribute [local irreducible] check emit support in
private theorem ready_poly :
    ComputableInPolyTime (fun p : XORSAT.System × (Plan × List Nat) =>
      if check p.2.1 p.2.2 then
        AffineBinaryAbsorption.solveBinary (p.1,(emit p.2.1 (support p.2.1 p.2.2)).relabel visible)
      else none) (encPair G (encPair P Ns)) O := by
  let src := snd G (encPair P Ns)
  let needed := emit_poly.comp (src.fst'.prod (support_poly.comp src))
  let encoded := (CNF.computableInPolyTime_relabel visible_poly).comp needed
  let run := AffineBinaryAbsorption.solveBinary_poly.comp ((fst G (encPair P Ns)).prod encoded)
  exact (check_poly.comp src).ite run (const none)

attribute [local irreducible] ProjectedAffine.guide prepare in
theorem finish_poly : ComputableInPolyTime finish Ts O := by
  let guide := ProjectedAffine.guide_poly
  let p := prepare_poly.comp (fst G Ts |>.prod (snd G Ts))
  exact (ready_poly.comp ((fst G Ts).prod (p.prod (labels_poly.comp (snd G Ts))))).comp (guide.prod id')

attribute [local irreducible] finish ProjectedAffine.close in
theorem solveTables_poly : ComputableInPolyTime solveTables Ts O :=
  finish_poly.comp ProjectedAffine.close_poly

#print axioms prepare_poly
#print axioms check_poly
#print axioms support_poly
#print axioms solveTables_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary
