import ResidualNAEQuadraticCliqueParityQuotientRun
import ResidualNAEQuadraticCliqueCubicNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 7800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev D := encPair Ns I
private abbrev Ds := encList D
private abbrev E := encEnergy
private abbrev Q := encPair U E
private abbrev X := encOption E
private abbrev O := encOption B

private theorem dedupWith {α β : Type} [BEq β] {A : α ↪ List Bool} {L : β ↪ List Bool}
    {f : α → List β} (rows : ComputableInPolyTime f A (encList L))
    (eq : ComputableInPolyTime (fun p : β × β => p.1 == p.2) (encPair L L) B) :
    ComputableInPolyTime (fun p => (f p).eraseDups) A (encList L) :=
  eraseDupsByWithInput (r := fun (_ : α) b c => b == c) rows
    (eq.comp ((fst (encPair A L) L).snd'.prod (snd (encPair A L) L)))

private theorem within_poly : ComputableInPolyTime (fun p : List Coupling × List Nat => withinWeight p.1 p.2)
    (encPair Ws Ns) I := by
  let count := (length_list_binary N).comp (snd Ws Ns)
  exact ((binary_le' count (const 1)).ite (const 0) TwoClasses.within_poly).of_enc_eq
    (fun p => by simp [withinWeight])

private theorem classes_poly : ComputableInPolyTime (fun p : List Coupling × List Nat => classes p.1 p.2)
    (encPair Ws Ns) (encList Ns) := by
  let S := encPair Ws Ns
  let J := encPair S N
  let data := (fst J N).fst'
  let u := (fst J N).snd'
  let test := TwoClasses.twins_poly.comp (data.prod (u.prod (snd J N)))
  let one := filterWithInput (test := fun (q : (List Coupling × List Nat) × Nat) v =>
    TwoClasses.twins q.1.1 q.1.2 q.2 v) (fst S N).snd' test
  let all := mapWithInput (f := fun (q : List Coupling × List Nat) u =>
    q.2.filter (TwoClasses.twins q.1 q.2 u)) (snd Ws Ns) one
  exact dedupWith all (beq (fst Ns Ns) (snd Ns Ns))

private theorem discover_poly : ComputableInPolyTime discover Ws Ds := by
  let one := (snd Ws Ns).prod within_poly
  have finish := mapWithInput (f := fun (es : List Coupling) ns => (ns,withinWeight es ns))
    (classes_poly.comp ((id' (encIn := Ws)).prod live_poly)) one
  exact finish

private theorem odd_names_poly : ComputableInPolyTime oddNames Ns Ns := by
  let size := length_list_binary N
  let head := listHeadDWithInput (id' (encIn := Ns)) (const 0)
  exact ((beq (binary_mod' size (const 2)) (const 0)).ite (const []) (cons' head (const []))).of_enc_eq
    (fun ns => by simp [oddNames])

private theorem cross_poly : ComputableInPolyTime (fun p : List Coupling × (Block × Block) =>
    cross p.1 p.2.1 p.2.2) (encPair Ws (encPair D D)) I := by
  let K := encPair D D
  let head := listHeadDWithInput (fst Ns I) (const 0)
  let ends := (head.comp (fst D D)).prod (head.comp (snd D D))
  exact TwoClasses.lookup_poly.comp ((fst Ws K).prod (ends.comp (snd Ws K)))

private theorem render_poly {names : Block → List Nat} (namesTime : ComputableInPolyTime names D Ns) :
    ComputableInPolyTime (fun p : List Coupling × Blocks => render names p.1 p.2)
      (encPair Ws Ds) Ws := by
  let S := encPair Ws Ds
  let K := encPair D D
  let b := snd S D
  let one := uniform_poly.comp ((namesTime.comp b).prod b.snd')
  have inside := flatMapWithInput (f := fun (_ : List Coupling × Blocks) b => uniform (names b) b.2)
    (snd Ws Ds) one
  let pair := snd S K
  let pairNames := (namesTime.comp pair.fst').prod (namesTime.comp pair.snd')
  let mass := cross_poly.comp ((fst S K).fst'.prod pair)
  let bridge := TwoClasses.crossing_poly.comp (pairNames.prod mass)
  have across := flatMapWithInput (f := fun (q : List Coupling × Blocks) (bc : Block × Block) =>
    TwoClasses.crossing (names bc.1) (names bc.2) (cross q.1 bc.1 bc.2))
    ((pairs_poly D).comp (snd Ws Ds)) bridge
  exact listAppend' inside across

private theorem compact_poly : ComputableInPolyTime compact Ws Ws :=
  filterWithInput (test := fun (_ : List Coupling) (r : Coupling) => r.2 != 0) (id' (encIn := Ws))
    (bool_not.comp (beq (snd Ws W).snd' (const 0)))

theorem fits_poly : ComputableInPolyTime (fun p : List Coupling × List Coupling => fits p.1 p.2)
    (encPair Ws Ws) B := by
  let S := encPair Ws Ws
  let count := length_list_binary W
  have every := allWithInput (test := fun (p : List Coupling × List Coupling) r => p.2.contains r)
    (fst Ws Ws) (contains (fst S W).snd' (snd S W))
  exact bool_and' (beq (count.comp (fst Ws Ws)) (count.comp (snd Ws Ws))) every

private theorem distinct_poly : ComputableInPolyTime distinctNames Ds B := by
  let flat := (flatten N).comp (map (fst Ns I))
  let unique := dedupWith flat (beq (fst N N) (snd N N))
  let count := length_list_binary N
  exact beq (count.comp flat) (count.comp unique)

private theorem dominant_poly : ComputableInPolyTime (fun p : List Coupling × Blocks => dominant p.1 p.2)
    (encPair Ws Ds) B := by
  let S := encPair Ws Ds
  let J := encPair S D
  let b := (fst J D).snd'
  let c := snd J D
  let w := cross_poly.comp ((fst J D).fst'.fst'.prod (b.prod c))
  let abs := intBin_natCast.comp (intBin_natAbs.comp w)
  have values := mapWithInput (f := fun (p : (List Coupling × Blocks) × Block) c =>
    ((cross p.1.1 p.2 c).natAbs : Int)) (fst S D).snd' abs
  have check := intBin_le' (intBin_sum.comp values) (snd S D).snd'
  exact allWithInput (test := fun (p : List Coupling × Blocks) b => decide (incident (cross p.1) b p.2 ≤ b.2))
    (snd Ws Ds) check

private theorem credit_poly : ComputableInPolyTime credit Ds I := by
  let size := (length_list_binary N).comp (fst Ns I)
  let half := intBin_natCast.comp (binary_div' size (const 2))
  exact intBin_sum.comp (map (intBin_mul' (snd Ns I) half))

attribute [local irreducible] Budget.normalize discover render compact in
theorem reduce_poly : ComputableInPolyTime reduce E X := by
  let e := fst E Ds
  let bs := snd E Ds
  let data := e.snd'.prod bs
  let input := compact_poly.comp ((render_poly (fst Ns I)).comp data)
  let output := compact_poly.comp ((render_poly (odd_names_poly.comp (fst Ns I))).comp data)
  let fit := fits_poly.comp (e.snd'.prod input)
  let ready := bool_and' (bool_and' (distinct_poly.comp bs) (dominant_poly.comp data)) fit
  let result := intBin_add' e.fst' (credit_poly.comp bs)
  let choice := ready.ite ((optionSome E).comp (result.prod output)) (const none)
  exact (choice.comp ((id' (encIn := E)).prod (discover_poly.comp (snd I Ws)))).comp Recover.normalize_poly

private theorem decide_reduced_poly : ComputableInPolyTime (fun q : Nat × Energy => decideReduced q.1 q.2) Q O := by
  let e := snd U E
  let empty := (listIsEmpty' W).comp e.snd'
  exact empty.ite ((optionSome B).comp (intBin_le' (const 0) e.fst')) Residual.terminal_poly

attribute [local irreducible] reduce decideReduced in
theorem attempt_poly : ComputableInPolyTime (fun q : Nat × Energy => attempt q.1 q.2) Q O := by
  let r := reduce_poly.comp (snd U E)
  let call := decide_reduced_poly.comp ((fst Q E).fst'.prod (snd Q E))
  have check := optionElimWithInput (body := fun (q : Nat × Energy) r => decideReduced q.1 r) r (const none) call
  exact check.of_enc_eq (fun q => by
    change O ((reduce q.2).bind (decideReduced q.1)) = O ((reduce q.2).elim none (decideReduced q.1))
    cases reduce q.2 <;> rfl)

theorem cubic_prefix_poly : ComputableInPolyTime cubicPrefix E E := by
  let count := ((length_list N).comp live_poly).comp (snd I Ws)
  have loop := Recover.FourBoundary.Closure.measured_poly (search := fun _ => Recover.Cubic.next)
    count (Recover.Cubic.next_poly.comp (snd U E)) (fun _ {_ _} hit => (Recover.Cubic.next_properties hit).1)
  exact loop.comp ((const (0 : Nat) (encOut := U)).prod id')

attribute [local irreducible] attempt cubicPrefix Recover.Cubic.Closure.run in
theorem run_poly : ComputableInPolyTime (fun q : Nat × Energy => run q.1 q.2) Q O := by
  let second := attempt_poly.comp ((fst U E).prod (cubic_prefix_poly.comp (snd U E)))
  exact Recover.FourBoundary.or_else_poly attempt_poly
    (Recover.FourBoundary.or_else_poly second Recover.Cubic.Closure.run_poly)

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let call := run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by unfold solve; cases compile f <;> rfl)

#print axioms reduce_poly
#print axioms attempt_poly
#print axioms cubic_prefix_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient
