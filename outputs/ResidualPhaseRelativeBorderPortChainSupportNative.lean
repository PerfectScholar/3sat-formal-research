import ResidualPhaseRelativeBorderPortChainSupport
import ResidualPhaseRelativeBorderPortChainBranchComponentNative
import ResidualPhaseRelativeBorderPortChainTablesNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Support

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableSem)
open Branch (capCheck capCheck_iff capCheck_poly)

def prepared (net : Network) : Tables := ParityLift.lift (normalize (tables net))

private theorem table_width {net : Network} (width : ∀ gs∈net, (scope gs).length≤3) :
    ∀ c∈tables net, c.scope.length≤3 := by
  intro c hc
  obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hc
  exact width gs used

theorem prepared_exact {net : Network} (width : ∀ gs∈net, (scope gs).length≤3) :
    (prepared net).Satisfiable Table.sem ↔ Feasible net :=
  (ParityLift.lift_exact _).trans ((normalize_sat (table_width width)).trans (tables_exact width))

theorem prepared_shape {net : Network} (width : ∀ gs∈net, (scope gs).length≤3)
    (cap : capCheck (prepared net)=true) : Branch.Shape (prepared net) := by
  apply Branch.lift_shape_of_tables _ _ _ _ _ cap
  · intro d used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    exact reduce_formed (table_width width c hc)
  · intro d used
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp used
    rfl
  · intro d used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    exact (reduce_scope c).length_le.trans (table_width width c hc)
  · intro d used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    exact (tables_scope_nodup net c hc).sublist (reduce_scope c)

def solve (net : Network) : Option Bool :=
  if narrow net then
    let f := prepared net
    if capCheck f then Branch.Components.runParts f else none
  else none

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) :
    b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    dsimp only at answer
    split at answer
    · rename_i cap
      have width := (narrow_iff _).mp thin
      exact (Branch.Components.runParts_sound (prepared_shape width cap) answer).trans (prepared_exact width)
    · simp at answer
  · simp at answer

theorem solve_complete_after_reduction {net : Network} (thin : narrow net=true)
    (cap : capCheck (prepared net)=true)
    (budget : ∀ g∈Branch.Components.parts (prepared net), Branch.within (g,Branch.selected g)=true) :
    ∃ b, solve net=some b := by
  simpa [solve,thin,cap] using Branch.Components.runParts_complete _ budget

theorem solve_complete {net : Network} (valid : Valid net)
    (budget : ∀ g∈Branch.Components.parts (prepared net), Branch.within (g,Branch.selected g)=true) :
    ∃ b, solve net=some b := by
  have thin := (narrow_iff _).mpr (fun gs used => by rw [scope_length]; exact (valid.1 gs used).2.1)
  have cap : capCheck (prepared net)=true := (capCheck_iff _).mpr (fun v =>
    ParityLift.lift_count_le _ (fun u =>
      ((normalize_vars (tables net)).count_le u).trans (by rw [tables_count]; exact valid.2 u)) v)
  exact solve_complete_after_reduction thin cap budget

private abbrev V := encNat
private abbrev B := encList encBool
private abbrev D := encList V
private abbrev T := encTable
private abbrev C := encConstraint T V
private abbrev E := encodeTables
private abbrev W := encList B
private abbrev Q := encPair C B

set_option maxHeartbeats 1300000

theorem retain_poly {A : Type} (encA : A ↪ List Bool) :
    ComputableInPolyTime (fun p : Mask × List A => retain p.1 p.2)
      (encPair B (encList encA)) (encList encA) :=
  ((map (snd encBool encA)).comp (filter (fst encBool encA))).comp
    (ComputableInPolyTime.zip encBool encA)

private theorem worlds_poly :
    ComputableInPolyTime (fun c : Constraint Table Nat => choices c.scope.length) C W :=
  choices_poly.comp ((length_list V).comp (encConstraint_scope_polyTime (id' (encIn := C))))

private theorem agrees_poly :
    ComputableInPolyTime (fun p : (Mask × Table) × (List Bool × List Bool) =>
      agrees p.1.1 p.1.2 p.2.1 p.2.2) (encPair (encPair B T) (encPair B B)) encBool := by
  let data := fst (encPair B T) (encPair B B)
  let words := snd (encPair B T) (encPair B B)
  have left := (retain_poly encBool).comp (data.fst'.prod words.fst')
  have right := (retain_poly encBool).comp (data.fst'.prod words.snd')
  have sx := computableInPolyTime_tableSem.comp (data.snd'.prod words.fst')
  have sy := computableInPolyTime_tableSem.comp (data.snd'.prod words.snd')
  exact bool_or' (bool_not.comp (beq left right)) (beq sx sy)

theorem test_poly : ComputableInPolyTime (fun p : Constraint Table Nat × Mask => test p.1 p.2) Q encBool := by
  let outer := fst C B
  let context := encPair Q B
  let input := fst context B
  let c := input.fst'.fst'
  let m := input.fst'.snd'
  have table := encConstraint_rel_polyTime c
  have compare := agrees_poly.comp ((m.prod table).prod (input.snd'.prod (snd context B)))
  have inner := allWithInput (test := fun (p : (Constraint Table Nat × Mask) × List Bool) (y : List Bool) =>
    agrees p.1.2 p.1.1.rel p.2 y) (worlds_poly.comp (fst Q B).fst') compare
  exact allWithInput (test := fun (p : Constraint Table Nat × Mask) (x : List Bool) =>
    (choices p.1.scope.length).all (agrees p.2 p.1.rel x)) (worlds_poly.comp outer) inner

theorem masksOfWidth_poly : ComputableInPolyTime (fun p : Constraint Table Nat × Nat => masksOfWidth p.1 p.2)
    (encPair C encUnary) (encOption B) := by
  let context := encPair C encUnary
  let data := fst context B
  let mask := snd context B
  have count := countWithInput mask (const true)
  have pass := test_poly.comp (data.fst'.prod mask)
  exact findWithInput (test := fun (p : Constraint Table Nat × Nat) (m : Mask) =>
    (m.count true==p.2) && test p.1 m) (worlds_poly.comp (fst C encUnary))
    (bool_and' (beq count data.snd') pass)

theorem choose_poly : ComputableInPolyTime choose C B := by
  let trial (k : Nat) := masksOfWidth_poly.comp ((id' (encIn := C)).prod (const k))
  have length := (length_list V).comp (encConstraint_scope_polyTime (id' (encIn := C)))
  have fallback := replicate length (const (encOut := encBool) true)
  have last := (trial 2).optionElimWithInput (body := fun _ m => m) fallback (snd C B)
  have middle := (trial 1).optionElimWithInput (body := fun _ m => m) last (snd C B)
  have first := (trial 0).optionElimWithInput (body := fun _ m => m) middle (snd C B)
  exact first.of_enc_eq (fun c => by
    cases h0 : masksOfWidth c 0 <;> cases h1 : masksOfWidth c 1 <;>
      cases h2 : masksOfWidth c 2 <;> simp [choose,h0,h1,h2])

private theorem projectConstraint_poly :
    ComputableInPolyTime (fun p : Constraint Table Nat × Mask => projectConstraint p.1 p.2) Q C := by
  let arg := fst C B
  let data := fst Q B
  let row := snd Q B
  have names := (retain_poly V).comp ((snd C B).prod (encConstraint_scope_polyTime arg))
  have test := computableInPolyTime_tableSem.comp ((encConstraint_rel_polyTime data.fst').prod row)
  have allowed := filterWithInput (test := fun (p : Constraint Table Nat × Mask) (w : List Bool) =>
    p.1.rel.sem w) (worlds_poly.comp arg) test
  have rows := mapWithInput (f := fun (p : Constraint Table Nat × Mask) (w : List Bool) => retain p.2 w)
    allowed ((retain_poly encBool).comp (data.snd'.prod row))
  have arity := unary_to_binary.comp ((length_list V).comp names)
  have rel : ComputableInPolyTime (fun p : Constraint Table Nat × Mask => (projectConstraint p.1 p.2).rel) Q T :=
    (arity.prod rows).of_enc_eq (fun _ => rfl)
  exact encConstraint_mk_polyTime rel names

attribute [local irreducible] choose projectConstraint

theorem normalize_poly : ComputableInPolyTime normalize E E := by
  have args : ComputableInPolyTime (fun c => (c,choose c)) C Q := (id' (encIn := C)).prod choose_poly
  have code := projectConstraint_poly.comp args
  have reducer : ComputableInPolyTime reduce C C := code.of_enc_eq (fun _ => rfl)
  exact map reducer

theorem prepared_poly : ComputableInPolyTime prepared encodeNet E :=
  ParityLift.lift_poly.comp (normalize_poly.comp tables_poly)

theorem solve_poly : ComputableInPolyTime solve encodeNet (encOption encBool) := by
  have inner := (capCheck_poly.comp prepared_poly).ite
    (Branch.Components.runParts_poly.comp prepared_poly) (const none)
  exact narrow_poly.ite inner (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Support
