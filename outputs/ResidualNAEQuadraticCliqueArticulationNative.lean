import ResidualNAEQuadraticCliqueArticulationSweep
import ResidualNAEQuadraticCliqueBridgeNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Articulation

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep_poly)
open ComponentMinimum (Tagged groups piece groups_poly piece_poly)

set_option maxHeartbeats 2150000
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
private abbrev R := encPair N (encPair Ns Ks)
private abbrev T := encPair N W
private abbrev Ts := encList T
private abbrev M := encOption I
private abbrev E := encEnergy
private abbrev O := encOption B

private theorem off_port_poly : ComputableInPolyTime (fun p : List Coupling × Nat => offPort p.1 p.2)
    (encPair Ws N) Ws := by
  let D := encPair Ws N
  let p := (fst D W).snd'
  let r := (snd D W).fst'
  let first := bool_not.comp (beq r.fst' p)
  let last := bool_not.comp (beq r.snd' p)
  have keep : ComputableInPolyTime (fun x : (List Coupling × Nat) × Coupling =>
      (!(x.2.1.1 == x.1.2)) && (!(x.2.1.2 == x.1.2))) (encPair D W) B := bool_and' first last
  exact filterWithInput (test := fun (p : List Coupling × Nat) (r : Coupling) =>
    (!(r.1.1 == p.2)) && (!(r.1.2 == p.2))) (fst Ws N) keep

attribute [local irreducible] offPort in
theorem routing_poly : ComputableInPolyTime (fun p : List Coupling × Nat => routing p.1 p.2) (encPair Ws N) R := by
  let outside := snd N Ws
  let ready := (fst N Ws).prod ((live_poly.comp outside).prod ((map (fst K I)).comp outside))
  exact ready.comp ((snd Ws N).prod off_port_poly)

private theorem tag_poly : ComputableInPolyTime (fun p : Route × List Coupling => tag p.1 p.2) (encPair R Ws) Ts := by
  let P := encPair R Ws
  let q := (fst P W).fst'
  let r := snd P W
  let u := r.fst'.fst'
  let v := r.fst'.snd'
  let endpoint := (beq u q.fst').ite v u
  have root : ComputableInPolyTime (fun p : (Route × List Coupling) × Coupling => owner p.1.1 p.2)
      (encPair P W) N := rep_poly.comp (q.snd'.prod endpoint)
  exact mapWithInput (f := fun (p : Route × List Coupling) (r : Coupling) => (owner p.1 r,r)) (snd R Ws) (root.prod r)

attribute [local irreducible] tag in
theorem parts_poly : ComputableInPolyTime (fun p : Route × List Coupling => parts p.1 p.2) (encPair R Ws) Bs := by
  have output := mapWithInput (f := fun (ts : Tagged) k => piece ts k) groups_poly piece_poly
  exact output.comp tag_poly

attribute [local irreducible] routing parts in
private theorem refine_poly : ComputableInPolyTime (fun p : (List Coupling × Blocks) × Nat =>
    refineAt p.1.1 p.1.2 p.2) (encPair (encPair Ws Bs) N) Bs := by
  let G := encPair Ws Bs
  let D := encPair G N
  have route : ComputableInPolyTime (fun p : (List Coupling × Blocks) × Nat => routing p.1.1 p.2) D R :=
    routing_poly.comp (((fst G N).fst').prod (snd G N))
  let H := encPair R Bs
  have child : ComputableInPolyTime (fun p : (Route × Blocks) × List Coupling => parts p.1.1 p.2)
      (encPair H Ws) Bs := parts_poly.comp ((fst H Ws).fst'.prod (snd H Ws))
  have opened : ComputableInPolyTime (fun p : Route × Blocks => p.2.flatMap (parts p.1)) H Bs :=
    flatMapWithInput (f := fun (p : Route × Blocks) (xs : List Coupling) => parts p.1 xs) (snd R Bs) child
  exact opened.comp (route.prod (fst G N).snd')

private theorem seed_poly : ComputableInPolyTime seed Ws Bs := by
  let nilTest := beq (length_list_binary W) (const 0)
  have branch := nilTest.ite (const (encOut := Bs) []) (cons' (id' (encIn := Ws)) (const []))
  exact branch.of_enc_eq (fun es => by cases es <;> simp [seed])

theorem encoded_size {es : List Coupling} {bs : Blocks} (h : WellFormed es bs) :
    (Bs bs).length ≤ 3*(Ws es).length := by
  have frame : (Bs bs).length = 2*(bs.map (fun b => (Ws b).length)).sum+bs.length := by
    clear h
    rw [length_encList Ws]
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have inner : (bs.map (fun b => (Ws b).length)).sum = (Ws es).length := by
    simp only [Ws,length_encList]
    exact h.2 (fun r => 2*(W r).length+1)
  have blockBound : bs.length ≤ (bs.map List.length).sum := by
    have enough (b : List Coupling) (hb : b ∈ bs) : 1 ≤ b.length := List.length_pos_of_ne_nil (h.1 b hb).2
    simpa [List.map_const',List.sum_replicate] using List.sum_le_sum enough
  have rowCount : (bs.map List.length).sum = es.length := by
    simpa [List.map_const',List.sum_replicate] using h.2 (fun _ => 1)
  have original : es.length ≤ (Ws es).length := length_le_length_encList W es
  omega

theorem split_all_poly : ComputableInPolyTime splitAll Ws Bs := by
  let inv (es : List Coupling) (_ : List Nat) (bs : Blocks) := WellFormed es bs
  exact (foldlWith_spec (step := refineAt) (id' (encIn := Ws)) live_poly seed_poly refine_poly inv seed_ok
    (fun _ _ _ p _ h => refine_preserves h p)
    (size := fun es => 3*(Ws es).length) ((PolyBounded.const 3).mul PolyBounded.self)
    (fun _ _ _ _ h => encoded_size h)).1

attribute [local irreducible] splitAll in
theorem minimum_poly : ComputableInPolyTime (fun p : Nat × List Coupling => minimum p.1 p.2) (encPair U Ws) M := by
  let D := encPair U Ws
  let es := snd U Ws
  let bs := split_all_poly.comp es
  let localCheck := ComponentMinimum.minimize_poly.comp ((fst D Ws).fst'.prod (snd D Ws))
  have outputs := mapWithInput (f := fun (p : Nat × List Coupling) b => ComponentMinimum.minimize p.1 b) bs localCheck
  exact ComponentMinimum.sum_answers_poly.comp outputs

private theorem reduced_poly : ComputableInPolyTime reduced E E := Bridge.strip_poly.comp normalize_poly

attribute [local irreducible] minimum in
theorem fast_poly : ComputableInPolyTime (fun p : Nat × Energy => fast p.1 p.2) (encPair U E) O := by
  let P := encPair U E
  let e := snd U E
  have approx : ComputableInPolyTime (fun p : Nat × Energy => minimum p.1 p.2.2) P M :=
    minimum_poly.comp ((fst U E).prod e.snd')
  let ret := (optionSome B).comp (intBin_le' (snd P I) (fst P I).snd'.fst')
  have raw := optionElimWithInput (body := fun (p : Nat × Energy) (v : Int) => some (decide (v ≤ p.2.1)))
    approx (const none) ret
  have finish : ComputableInPolyTime (fun p : Nat × Energy =>
      (minimum p.1 p.2.2).map (fun v => decide (v ≤ p.2.1))) P O :=
    raw.of_enc_eq (fun p => by cases minimum p.1 p.2.2 <;> rfl)
  exact finish.comp ((fst U E).prod (reduced_poly.comp e))

theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let P := encPair encCNF E
  let e := snd encCNF E
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let arguments := (size.comp (fst encCNF E)).prod e
  let start := fast_poly.comp arguments
  let rest := Bridge.run_poly.comp arguments
  have result := optionElimWithInput (body := fun (_ : CNF Nat × Energy) b => some b) start rest ((optionSome B).comp (snd P B))
  have dispatch : ComputableInPolyTime (fun p : CNF Nat × Energy =>
      (fast p.1.length p.2).orElse (fun _ => Bridge.run p.1.length p.2)) P O :=
    result.of_enc_eq (fun p => by cases h : fast p.1.length p.2 <;> simp [h])
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e =>
    (fast f.length e).orElse (fun _ => Bridge.run f.length e)) compile_poly (const none) dispatch
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms encoded_size
#print axioms split_all_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Articulation
