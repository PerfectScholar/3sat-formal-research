import ResidualNAEQuadraticCliquePairBoundaryEntry
import ResidualNAEQuadraticCliqueArticulationNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open ComponentMinimum (Tagged groups_poly piece_poly sum_answers_poly)

set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev Ns := encList N
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Bs := encList Ws
private abbrev R := encPair K (encPair Ns Ks)
private abbrev T := encPair N W
private abbrev Ts := encList T
private abbrev M := encOption I
private abbrev Ms := encList M
private abbrev E := encEnergy
private abbrev O := encOption B
private abbrev P := encPair U K
private abbrev Q := encPair P B
private abbrev TableCode := encList (encPair N (encPair N B))

private theorem internal_poly : ComputableInPolyTime (fun x : Key × Nat => internal x.1 x.2) (encPair K N) B := by
  let p := fst K N
  let x := snd K N
  exact bool_and' (bool_not.comp (beq x p.fst')) (bool_not.comp (beq x p.snd'))

attribute [local irreducible] internal in
private theorem outside_poly : ComputableInPolyTime (fun x : Key × List Coupling => outside x.1 x.2) (encPair K Ws) Ws := by
  let F := encPair K Ws
  let p := (fst F W).fst'
  let r := (snd F W).fst'
  have first : ComputableInPolyTime (fun x : (Key × List Coupling) × Coupling => internal x.1.1 x.2.1.1)
      (encPair F W) B := internal_poly.comp (p.prod r.fst')
  have last : ComputableInPolyTime (fun x : (Key × List Coupling) × Coupling => internal x.1.1 x.2.1.2)
      (encPair F W) B := internal_poly.comp (p.prod r.snd')
  exact filterWithInput (test := fun (x : Key × List Coupling) (r : Coupling) => internal x.1 r.1.1 && internal x.1 r.1.2)
    (snd K Ws) (bool_and' first last)

attribute [local irreducible] outside in
private theorem routing_poly : ComputableInPolyTime (fun x : Key × List Coupling => routing x.1 x.2) (encPair K Ws) R := by
  let used := snd K Ws
  let ready := (fst K Ws).prod ((live_poly.comp used).prod ((map (fst K I)).comp used))
  exact ready.comp ((fst K Ws).prod outside_poly)

attribute [local irreducible] internal in
private theorem tag_poly : ComputableInPolyTime (fun x : Route × List Coupling => tag x.1 x.2) (encPair R Ws) Ts := by
  let F := encPair R Ws
  let q := (fst F W).fst'
  let r := snd F W
  let u := r.fst'.fst'
  let v := r.fst'.snd'
  let endpoint := (internal_poly.comp (q.fst'.prod u)).ite u v
  have root : ComputableInPolyTime (fun x : (Route × List Coupling) × Coupling => owner x.1.1 x.2)
      (encPair F W) N := rep_poly.comp (q.snd'.prod endpoint)
  have record : ComputableInPolyTime (fun x : (Route × List Coupling) × Coupling => (owner x.1.1 x.2,x.2))
      (encPair F W) T := root.prod r
  exact mapWithInput (f := fun (x : Route × List Coupling) (r : Coupling) => (owner x.1 r,r)) (snd R Ws) record

attribute [local irreducible] routing tag in
theorem pieces_poly : ComputableInPolyTime (fun x : Key × List Coupling => pieces x.1 x.2) (encPair K Ws) Bs := by
  have emit := mapWithInput (f := fun (ts : Tagged) k => ComponentMinimum.piece ts k) groups_poly piece_poly
  exact emit.comp (tag_poly.comp (routing_poly.prod (snd K Ws)))

private theorem conditioned_poly : ComputableInPolyTime (fun x : (Key × Bool) × List Coupling => conditioned x.1.1 x.1.2 x.2)
    (encPair (encPair K B) Ws) E := by
  let x := fst (encPair K B) Ws
  let ps := cons' (x.fst'.snd'.prod (x.fst'.fst'.prod x.snd')) (const (encOut := TableCode) [])
  exact Budget.transport_poly.comp (ps.prod ((const 0).prod (snd (encPair K B) Ws)))

attribute [local irreducible] conditioned Articulation.minimum in
theorem local_cost_poly : ComputableInPolyTime (fun x : (Nat × Key) × Bool × List Coupling =>
    localCost x.1.1 x.1.2 x.2.1 x.2.2) (encPair P (encPair B Ws)) M := by
  let F := encPair P (encPair B Ws)
  let args := fst P (encPair B Ws)
  let b := (snd P (encPair B Ws)).fst'
  let rows := (snd P (encPair B Ws)).snd'
  let make := conditioned_poly.comp ((args.snd'.prod b).prod rows)
  let c := snd U E
  have bound : ComputableInPolyTime (fun x : Nat × Energy => Articulation.minimum x.1 x.2.2) (encPair U E) M :=
    Articulation.minimum_poly.comp ((fst U E).prod c.snd')
  have shift := optionMapWithInput (f := fun (x : Nat × Energy) (v : Int) => v - x.2.1) bound
    (intBin_sub' (snd (encPair U E) I) (fst (encPair U E) I).snd'.fst')
  exact shift.comp (args.fst'.prod make)

attribute [local irreducible] localCost in
private theorem arm_poly : ComputableInPolyTime (fun x : ((Nat × Key) × Bool) × Articulation.Blocks =>
    arm x.1.1.1 x.1.1.2 x.2 x.1.2) (encPair Q Bs) M := by
  let F := encPair Q Bs
  let arg := (fst F Ws).fst'
  let row := snd F Ws
  have read := mapWithInput (f := fun (x : ((Nat × Key) × Bool) × Articulation.Blocks) ys => localCost x.1.1.1 x.1.1.2 x.1.2 ys)
    (snd Q Bs) (local_cost_poly.comp (arg.fst'.prod (arg.snd'.prod row)))
  exact sum_answers_poly.comp read

private theorem minimum_of_poly : ComputableInPolyTime (fun x : Option Int × Option Int => minimumOf x.1 x.2)
    (encPair M M) M := by
  let F := encPair M M
  let G := encPair F I
  let x := (fst G I).snd'
  let y := snd G I
  have choose : ComputableInPolyTime (fun p : (Option Int × Option Int) × Int × Int => min p.2.1 p.2.2)
      (encPair F (encPair I I)) I :=
    ((intBin_le' (snd F (encPair I I)).fst' (snd F (encPair I I)).snd').ite_decide
      (snd F (encPair I I)).fst' (snd F (encPair I I)).snd').of_enc_eq (fun p => by simp [min_def])
  have next := optionMapWithInput (f := fun (p : (Option Int × Option Int) × Int) (v : Int) => min p.2 v)
    (fst F I).snd' (choose.comp ((fst G I).fst'.prod (x.prod y)))
  have result := optionElimWithInput (body := fun (p : Option Int × Option Int) (u : Int) => p.2.map (min u))
    (fst M M) (const none) next
  exact result.of_enc_eq (fun x => by cases x.1 <;> rfl)

attribute [local irreducible] internal in
private theorem touches_interior_poly : ComputableInPolyTime (fun x : Key × List Coupling => touchesInterior x.1 x.2)
    (encPair K Ws) B := by
  let F := encPair K Ws
  let p := (fst F W).fst'
  let r := (snd F W).fst'
  have first : ComputableInPolyTime (fun x : (Key × List Coupling) × Coupling => internal x.1.1 x.2.1.1)
      (encPair F W) B := internal_poly.comp (p.prod r.fst')
  have last : ComputableInPolyTime (fun x : (Key × List Coupling) × Coupling => internal x.1.1 x.2.1.2)
      (encPair F W) B := internal_poly.comp (p.prod r.snd')
  exact anyWithInput (test := fun (x : Key × List Coupling) (r : Coupling) => internal x.1 r.1.1 || internal x.1 r.1.2)
    (snd K Ws) (bool_or' first last)

attribute [local irreducible] touchesInterior in
private theorem proper_split_poly : ComputableInPolyTime (fun x : Key × Articulation.Blocks => properSplit x.1 x.2)
    (encPair K Bs) B := by
  let F := encPair K Bs
  have active : ComputableInPolyTime (fun x : (Key × Articulation.Blocks) × List Coupling => touchesInterior x.1.1 x.2)
      (encPair F Ws) B := touches_interior_poly.comp ((fst F Ws).fst'.prod (snd F Ws))
  have retained := filterWithInput (test := fun (x : Key × Articulation.Blocks) ys => touchesInterior x.1 ys) (snd K Bs) active
  exact binary_le' (const 2) ((length_list_binary Ws).comp retained)

attribute [local irreducible] pieces properSplit arm minimumOf in
theorem attempt_poly : ComputableInPolyTime (fun x : (Nat × List Coupling) × Key => attempt x.1.1 x.1.2 x.2)
    (encPair (encPair U Ws) K) M := by
  let F := encPair U Ws
  let p := snd F K
  let bs := pieces_poly.comp (p.prod (fst F K).snd')
  let params := (fst F K).fst'.prod p
  let G := encPair P Bs
  let base := fst P Bs
  let blocks := snd P Bs
  let test := proper_split_poly.comp (base.snd'.prod blocks)
  let left := arm_poly.comp ((base.prod (const false)).prod blocks)
  let right := arm_poly.comp ((base.prod (const true)).prod blocks)
  have branch : ComputableInPolyTime (fun x : (Nat × Key) × Articulation.Blocks =>
      if properSplit x.1.2 x.2 then minimumOf (arm x.1.1 x.1.2 x.2 false) (arm x.1.1 x.1.2 x.2 true) else none) G M :=
    test.ite (minimum_of_poly.comp (left.prod right)) (const none)
  exact branch.comp (params.prod bs)

private theorem pairs_poly : ComputableInPolyTime (fun names : List Nat => names.flatMap (fun x =>
    (names.filter (fun y => decide (x < y))).map (fun y => (x,y)))) Ns Ks := by
  let F := encPair Ns N
  let left := (fst F N).snd'
  let right := snd F N
  have keep := filterWithInput (test := fun (p : List Nat × Nat) y => decide (p.2 < y)) (fst Ns N) (binary_lt' left right)
  have collect := mapWithInput (f := fun (p : List Nat × Nat) (y : Nat) => (p.2,y)) keep (left.prod right)
  exact flatMapWithInput (f := fun (xs : List Nat) (x : Nat) => (xs.filter (fun y => decide (x < y))).map (fun y => (x,y)))
    (id' (encIn := Ns)) collect

theorem candidates_poly : ComputableInPolyTime candidates Ws Ks := pairs_poly.comp live_poly

attribute [local irreducible] candidates attempt in
theorem search_poly : ComputableInPolyTime (fun x : Nat × List Coupling => search x.1 x.2) (encPair U Ws) M :=
  findSome_poly (offer := fun (x : Nat × List Coupling) p => attempt x.1 x.2 p)
    (candidates_poly.comp (snd U Ws)) attempt_poly

private theorem reduced_poly : ComputableInPolyTime Articulation.reduced E E := Bridge.strip_poly.comp normalize_poly

attribute [local irreducible] Articulation.reduced search in
theorem fast_poly : ComputableInPolyTime (fun x : Nat × Energy => fast x.1 x.2) (encPair U E) O := by
  let F := encPair U E
  let ready := (fst U E).prod (reduced_poly.comp (snd U E))
  let c := (fst F I).snd'
  have chosen : ComputableInPolyTime (fun x : Nat × Energy => search x.1 x.2.2) F M :=
    search_poly.comp ((fst U E).prod (snd U E).snd')
  have compare := optionMapWithInput (f := fun (x : Nat × Energy) (v : Int) => decide (v ≤ x.2.1)) chosen
    (intBin_le' (snd F I) c.fst')
  exact compare.comp ready

private theorem orElse_poly {A : Type} {enc : A ↪ List Bool} {f g : A → Option Bool}
    (first : ComputableInPolyTime f enc O) (next : ComputableInPolyTime g enc O) :
    ComputableInPolyTime (fun x => (f x).orElse (fun _ => g x)) enc O := by
  have h := optionElimWithInput (body := fun (_ : A) (b : Bool) => some b) first next
    ((optionSome B).comp (snd enc B))
  exact h.of_enc_eq (fun x => by cases f x <;> rfl)

attribute [local irreducible] Articulation.fast fast Bridge.run in
theorem run_poly : ComputableInPolyTime (fun x : Nat × Energy => run x.1 x.2) (encPair U E) O :=
  orElse_poly Articulation.fast_poly (orElse_poly fast_poly Bridge.run_poly)

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let F := encPair encCNF E
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  have call : ComputableInPolyTime (fun x : CNF Nat × Energy => run x.1.length x.2) F O :=
    run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms pieces_poly
#print axioms local_cost_poly
#print axioms search_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary
