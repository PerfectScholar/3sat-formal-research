import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarky
import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceNative

namespace CanonicalResidual.NAE.LowOccurrence.PrefixAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 18000
set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev Q := encPair C V
private abbrev Z := encList V

theorem pair_rows_poly : ComputableInPolyTime pairRows C C :=
  map (listTakeWithInput (id' (encIn := R)) (const (encOut := encUnary) 2))

theorem grow_poly : ComputableInPolyTime (fun p : Formula × List Nat => grow p.1 p.2) Q V := by
  let frame := fst Q N
  let name := snd Q N
  let next := vars_poly.comp (pair_rows_poly.comp TwoTerminal.localRows_poly)
  let keep := bool_or' (contains frame.snd' name) (contains (next.comp frame) name)
  let known := (CNF.computableInPolyTime_distinctVars N).comp (fst C V)
  exact filterWithInput (test := fun (p : Formula × List Nat) x =>
    p.2.contains x || (pairRows (TwoTerminal.localRows p.1 p.2)).vars.contains x) known keep

private theorem iterate_size (f : Formula) (v : Nat) (i : Nat) :
    (V ((grow f)^[i] [v])).length ≤ (V [v]).length + (V f.distinctVars).length := by
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact (length_encList_sublist N List.filter_sublist).trans (Nat.le_add_left _ _)

theorem seed_scope_poly : ComputableInPolyTime (fun p : Formula × Nat => seedScope p.1 p.2) (encPair C N) V := by
  let source := fst C N
  let known := (CNF.computableInPolyTime_distinctVars N).comp source
  let initial := cons' (snd C N) (const (encOut := V) [])
  let step := grow_poly.comp ((fst (encPair C N) V).fst'.prod (snd (encPair C N) V))
  let cost := initial.polyBounded_length.add known.polyBounded_length
  exact iterateWith (step := fun (p : Formula × Nat) h => grow p.1 h) id'
    ((length_list N).comp known) initial step cost (fun p i _ => iterate_size p.1 p.2 i)

theorem scopes_poly : ComputableInPolyTime scopes C Z :=
  (AutarkyProfile.dedup_poly V).comp
    (mapWithInput (f := seedScope) (CNF.computableInPolyTime_distinctVars N) seed_scope_poly)

private theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem pair_test_poly : ComputableInPolyTime (fun p : List Nat × Row => pairTest p.1 p.2) (encPair V R) C := by
  let row := snd V R
  let names := fst V R
  let tail := (listTail L).comp row
  let first := listHeadDWithInput row (const (0,false))
  let second := listHeadDWithInput tail (const (0,false))
  let empty := (listIsEmpty' L).comp tail
  let covered := bool_and' (contains names first.fst') (contains names second.fst')
  let positive := cons' first (cons' second (const (encOut := R) []))
  let negative := cons' (opposite_poly.comp first) (cons' (opposite_poly.comp second) (const (encOut := R) []))
  let emits := cons' positive (cons' negative (const (encOut := C) []))
  let reject := const (encIn := encPair V R) (encOut := C) [[]]
  refine (empty.ite reject (covered.ite emits reject)).of_enc_eq ?_
  rintro ⟨h,_ | ⟨l,_ | ⟨k,t⟩⟩⟩
  · rfl
  · rfl
  · rfl

theorem test_poly : ComputableInPolyTime (fun p : Formula × List Nat => test p.1 p.2) Q C := by
  let context := fst Q R
  let row := snd Q R
  exact flatMapWithInput (f := fun (p : Formula × List Nat) r => pairTest p.2 r)
    TwoTerminal.localRows_poly (pair_test_poly.comp (context.snd'.prod row))

theorem accepts_poly : ComputableInPolyTime (fun p : Formula × List Nat => accepts p.1 p.2) Q B :=
  TwoSAT.computableInPolyTime_solve.comp test_poly

theorem mask_poly : ComputableInPolyTime mask C V :=
  (flatten N).comp (filterWithInput (test := accepts) scopes_poly accepts_poly)

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod mask_poly)

#print axioms test_poly
#print axioms mask_poly
#print axioms reduce_poly

end CanonicalResidual.NAE.LowOccurrence.PrefixAutarky
