import ResidualScopeGuardHiddenOracle
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionXorBudget

/-! The hidden-transversal inputs have a uniform polynomial bit-time encoder. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardHidden

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def natIndices (n : Nat) : List (Nat × Bool) :=
  (List.range n).flatMap fun i => [(i,false),(i,true)]

def wordDirection (mode : Option (List Bool)) (p : Nat × Bool) : Bool :=
  mode.elim false fun word => p.2 == word.getD p.1 false

def rawGroup (mode : Option (List Bool)) (p : Nat × Bool) : CNF Nat :=
  [[(keyName p.1 p.2,true),(pairName p.1,p.2)],
    (keyName p.1 p.2,true) :: link (wordDirection mode p) p.1]

def materialize (p : Nat × Option (List Bool)) : CNF Nat :=
  baseRows p.1 ++ (natIndices p.1).flatMap (rawGroup p.2)

def materializedScope (n : Nat) : List Nat := (natIndices n).map fun p => keyName p.1 p.2

def materializedQuery (p : Nat × Option (List Bool)) : CNF Nat × List Nat :=
  (materialize p,materializedScope p.1)

private theorem natIndices_eq (n : Nat) :
    natIndices n = (indices n).map (fun p => (p.1.val,p.2)) := by
  rw [natIndices,indices,List.map_flatMap,← List.map_coe_finRange_eq_range,List.flatMap_map]
  rfl

private theorem direction_eq {n : Nat} (mode : Option (Word n)) (i : Fin n) (b : Bool) :
    wordDirection (mode.map List.ofFn) (i.val,b) = direction mode i b := by
  cases mode with
  | none => rfl
  | some w => simp [wordDirection,direction,List.getD_eq_getElem?_getD]

theorem materialize_exact {n : Nat} (mode : Option (Word n)) :
    materialize (n,mode.map List.ofFn) = encoded mode := by
  simp only [materialize,encoded,natIndices_eq,List.flatMap_map]
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p _
  simp [rawGroup,guardRows,groupRows,direction_eq]

theorem materializedScope_exact (n : Nat) : materializedScope n = scope n := by
  rw [materializedScope,natIndices_eq,scope,List.map_map]
  rfl

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev W := encList B
private abbrev OW := encOption W
private abbrev S := encPair U OW
private abbrev I := encPair U B
private abbrev IS := encList I
private abbrev G := encPair OW I

private theorem pairName_poly : ComputableInPolyTime pairName U N :=
  binary_add' (binary_mul' (const 4) unary_to_binary) (const 1)

private theorem node_poly : ComputableInPolyTime node U N :=
  binary_add' (binary_mul' (const 4) unary_to_binary) (const 3)

private theorem key_poly : ComputableInPolyTime (fun p : Nat × Bool => keyName p.1 p.2) I N := by
  have base := binary_mul' (const 4) (unary_to_binary.comp (fst U B))
  have sign := (snd U B).ite (const (encOut := N) 2) (const (encOut := N) 0)
  exact binary_add' base sign

theorem indices_poly : ComputableInPolyTime natIndices U IS := by
  let i := snd U U
  let first := i.prod (const (encOut := B) false)
  let second := i.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : Nat) i => [(i,false),(i,true)]) (unary_range' (id' (encIn := U)))
    (cons' first (cons' second (const [])))

private theorem wordDirection_poly : ComputableInPolyTime (fun p : Option (List Bool) × (Nat × Bool) =>
    wordDirection p.1 p.2) G B := by
  let q := fst G W
  let word := snd G W
  let bit := q.snd'.snd'
  let nth := listGetDWithInput word q.snd'.fst' false
  exact optionElimWithInput (body := fun (p : Option (List Bool) × (Nat × Bool)) (word : List Bool) =>
    p.2.2 == word.getD p.2.1 false) (fst OW I) (const false) (beq bit nth)

private theorem rawGroup_poly : ComputableInPolyTime (fun p : Option (List Bool) × (Nat × Bool) =>
    rawGroup p.1 p.2) G C := by
  let i := snd OW I
  let key := (key_poly.comp i).prod (const (encOut := B) true)
  let unit := (pairName_poly.comp i.fst').prod i.snd'
  let first := cons' key (cons' unit (const []))
  let dir := wordDirection_poly
  let src := (node_poly.comp i.fst').prod (bool_not.comp dir)
  let dst := (node_poly.comp (unary_add' i.fst' (const 1))).prod dir
  let second := cons' key (cons' src (cons' dst (const [])))
  exact cons' first (cons' second (const []))

private theorem base_poly : ComputableInPolyTime baseRows U C := by
  let tail := cons' (node_poly.prod (const (encOut := B) false)) (const (encOut := R) [])
  exact cons' (const (encOut := R) [(node 0,true)]) (cons' tail (const []))

attribute [local irreducible] rawGroup baseRows natIndices

set_option maxHeartbeats 850000 in
theorem materialize_poly : ComputableInPolyTime materialize S C := by
  let context := fst S I
  let i := snd S I
  have read : ComputableInPolyTime (fun p : (Nat × Option (List Bool)) × (Nat × Bool) => (p.1.2,p.2))
      (encPair S I) G := context.snd'.prod i
  have groups := rawGroup_poly.comp read
  have rows := flatMapWithInput (f := fun (p : Nat × Option (List Bool)) (i : Nat × Bool) => rawGroup p.2 i)
    (indices_poly.comp (fst U OW)) groups
  have machine := listAppend' (base_poly.comp (fst U OW)) rows
  apply machine.of_enc_eq
  intro p
  apply congrArg (fun f : CNF Nat => C f)
  rfl

theorem materializedScope_poly : ComputableInPolyTime materializedScope U (encList N) :=
  (map key_poly).comp indices_poly

theorem materializedQuery_poly : ComputableInPolyTime materializedQuery S (encPair C (encList N)) :=
  materialize_poly.prod (materializedScope_poly.comp (fst U OW))

def baseBits (n : Nat) : Nat :=
  (encPair C (encList N) (encoded (none : Option (Word n)),scope n)).length

theorem base_size : ∃ c d : Nat, ∀ n, baseBits n + 1 ≤ c*(n+1)^d := by
  obtain ⟨c,d,bound⟩ := materializedQuery_poly.polyBounded_length.exists_le
  refine ⟨(c+1)*3^d,d,fun n => ?_⟩
  have size := bound (n,none)
  have values : materializedQuery (n,none) = (encoded (none : Option (Word n)),scope n) :=
    Prod.ext (materialize_exact (none : Option (Word n))) (materializedScope_exact n)
  rw [values] at size
  change baseBits n ≤ c*((S (n,none)).length+1)^d at size
  have code : (S (n,none)).length+1 ≤ 3*(n+1) := by
    simp [S,OW,encUnary_apply]
    omega
  have positive : 0 < (3*(n+1))^d := by positivity
  calc
    baseBits n + 1 ≤ c*((S (n,none)).length+1)^d + 1 := by omega
    _ ≤ c*(3*(n+1))^d + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_left code _)) 1
    _ ≤ (c+1)*(3*(n+1))^d := by rw [Nat.add_mul,Nat.one_mul]; omega
    _ = (c+1)*3^d*(n+1)^d := by rw [mul_pow,mul_assoc]

open Filter in
theorem no_fixed_polynomial_queries (s : ∀ n, Strategy n)
    (acceptBase : ∀ n, 0 < n → verdict (reply none) (s n) = true)
    (rejectHidden : ∀ n, 0 < n → ∀ w : Word n, verdict (reply (some w)) (s n) = false) :
    ¬ ∃ c d : Nat, ∀ n, 0 < n → (transcript (reply none) (s n)).length ≤ c*(baseBits n+1)^d := by
  rintro ⟨c,d,budget⟩
  obtain ⟨factor,degree,sz⟩ := base_size
  have eventuallyBig :=
    CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.polynomial_below_two_pow
      (c*factor^d) (degree*d)
  obtain ⟨threshold,grows⟩ := eventually_atTop.mp eventuallyBig
  let n := threshold+1
  have pos : 0 < n := by dsimp [n]; omega
  have low := query_lower_bound pos (s n) (acceptBase n pos) (rejectHidden n pos)
  have high := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (sz n) d)
  rw [mul_pow,← pow_mul,← mul_assoc] at high
  exact (Nat.not_lt_of_ge ((low.trans (budget n pos)).trans high)) (grows n (by dsimp [n]; omega))

end CanonicalResidual.PinSummary.ExteriorScope.GuardHidden
