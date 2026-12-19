import ResidualConflictTransversalCases

/-! Recover the two-block case from the original binary CNF without a graph witness. -/
namespace CanonicalResidual.ConflictTransversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityElimination.WidthTwo.IsolatedTriangles (capEscape)

def negativeRow (r : Clause Nat) : Bool := r.all (fun l => !l.2)

def edgeRow (r : Clause Nat) : Bool := decide (r.length = 2) && r.all Prod.snd

def endpoints (r : Clause Nat) : Nat × Nat := ((r.headD (0,false)).1,(r.tail.headD (0,false)).1)

def shapeCheck (f : CNF Nat) : Bool := f.all fun r => negativeRow r || edgeRow r

def decodeRows (f : CNF Nat) : Instance Nat :=
  ((f.filter negativeRow).map (List.map Prod.fst), (f.filter (fun r => !(negativeRow r))).map endpoints)

def decode (f : CNF Nat) : Option (Instance Nat) :=
  if shapeCheck f then some (decodeRows f) else none

private theorem negative_roundTrip {r : Clause Nat} (valid : negativeRow r = true) :
    (r.map Prod.fst).map (fun v => (v,false)) = r := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id r]
  apply List.map_congr_left
  rintro ⟨v,sign⟩ used
  have bits : sign = false := by simpa using List.all_eq_true.mp valid (v,sign) used
  subst sign
  rfl

private theorem edge_roundTrip {r : Clause Nat} (valid : edgeRow r = true) :
    [((endpoints r).1,true),((endpoints r).2,true)] = r := by
  rcases r with _ | ⟨⟨v,b⟩,_ | ⟨⟨w,c⟩,_ | ⟨l,ls⟩⟩⟩ <;> simp [edgeRow] at valid
  simp [endpoints,valid.1,valid.2]

private theorem other_is_edge {f : CNF Nat} {r : Clause Nat} (valid : shapeCheck f = true)
    (used : r ∈ f) (other : !(negativeRow r) = true) : edgeRow r = true := by
  have checked := List.all_eq_true.mp valid r used
  simp only [Bool.or_eq_true] at checked
  rcases checked with neg | pos
  · simp [neg] at other
  · exact pos

theorem decoded_rows {f : CNF Nat} {g : Instance Nat} (hit : decode f = some g) :
    ∀ r, r ∈ formula g ↔ r ∈ f := by
  by_cases valid : shapeCheck f = true
  · have same : decodeRows f = g := by simpa [decode,valid] using hit
    subst g
    intro r
    rw [formula,List.mem_append]
    constructor
    · rintro (left | right)
      · obtain ⟨B,inB,rfl⟩ := List.mem_map.mp left
        obtain ⟨row,filtered,rfl⟩ := List.mem_map.mp inB
        obtain ⟨used,neg⟩ := List.mem_filter.mp filtered
        simpa only [negative_roundTrip neg] using used
      · obtain ⟨e,inEdges,rfl⟩ := List.mem_map.mp right
        obtain ⟨row,filtered,rfl⟩ := List.mem_map.mp inEdges
        obtain ⟨used,no⟩ := List.mem_filter.mp filtered
        simpa only [edge_roundTrip (other_is_edge valid used no)] using used
    · intro used
      by_cases neg : negativeRow r = true
      · exact Or.inl (List.mem_map.mpr ⟨r.map Prod.fst,
          List.mem_map_of_mem (List.mem_filter.mpr ⟨used,neg⟩),negative_roundTrip neg⟩)
      · have other : !(negativeRow r) = true := by simp [neg]
        exact Or.inr (List.mem_map.mpr ⟨endpoints r,
          List.mem_map_of_mem (List.mem_filter.mpr ⟨used,other⟩),edge_roundTrip (other_is_edge valid used other)⟩)
  · simp [decode,valid] at hit

theorem decode_exact {f : CNF Nat} {g : Instance Nat} (hit : decode f = some g) :
    HasTransversal g ↔ f.Satisfiable := by
  apply (formula_sat g).symm.trans
  apply exists_congr
  intro a
  simp only [CNF.eval_eq_true_iff,decoded_rows hit]

def solveRaw (f : CNF Nat) : Option Bool := (decode f).elim none tryTwo

theorem solveRaw_exact {f : CNF Nat} {b : Bool} (hit : solveRaw f = some b) : b = true ↔ f.Satisfiable := by
  cases parsed : decode f with
  | none => simp [solveRaw,parsed] at hit
  | some g => exact (tryTwo_exact (by simpa [solveRaw,parsed] using hit)).trans (decode_exact parsed)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encChoices := encList encNat
private abbrev encEdge := encPair encNat encNat
private abbrev encGraph := encInstance encNat

private theorem negativeRow_poly : ComputableInPolyTime negativeRow encRow encBool := by
  have sign : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.2.2)
      (encPair encRow encLit) encBool := (snd encRow encLit).snd'
  exact allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => !l.2)
    (id' (encIn := encRow)) (bool_not.comp sign)

private theorem edgeRow_poly : ComputableInPolyTime edgeRow encRow encBool := by
  have two := decide_eq' (length_list encLit) (const 2)
  have signs := allWithInput (test := fun (_ : Clause Nat) l => l.2) id' (snd encRow encLit).snd'
  exact bool_and' two signs

private theorem endpoints_poly : ComputableInPolyTime endpoints encRow encEdge := by
  let head := listHeadDWithInput (id' (encIn := encRow)) (const ((0,false) : Literal Nat))
  exact head.fst'.prod (head.comp (listTail encLit)).fst'

private theorem shapeCheck_poly : ComputableInPolyTime shapeCheck encCNF encBool :=
  allWithInput (test := fun (_ : CNF Nat) r => negativeRow r || edgeRow r) id'
    ((bool_or' negativeRow_poly edgeRow_poly).comp (snd encCNF encRow))

private theorem decodeRows_poly : ComputableInPolyTime decodeRows encCNF encGraph := by
  let row := snd encCNF encRow
  have partition := negativeRow_poly.comp row
  have blocks := filterWithInput (test := fun (_ : CNF Nat) r => negativeRow r) id' partition
  have edges := filterWithInput (test := fun (_ : CNF Nat) r => !(negativeRow r)) id' (bool_not.comp partition)
  let names := ComputableInPolyTime.map (fst encNat encBool)
  exact ((ComputableInPolyTime.map names).comp blocks).prod ((ComputableInPolyTime.map endpoints_poly).comp edges)

theorem decode_poly : ComputableInPolyTime decode encCNF (encOption encGraph) :=
  shapeCheck_poly.ite ((optionSome encGraph).comp decodeRows_poly) (const none)

theorem solveRaw_poly : ComputableInPolyTime solveRaw encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) g => tryTwo g) decode_poly (const none)
    (tryTwo_poly.comp (snd encCNF encGraph))

def solve (f : CNF Nat) : Option Bool :=
  match solveRaw f with
  | some b => some b
  | none => SemanticMinorityGuards.solve f

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases raw : solveRaw f with
  | none => exact SemanticMinorityGuards.solve_exact (by simpa [solve,raw] using hit)
  | some yes =>
    have same : yes = b := by simpa [solve,raw] using hit
    rw [← same]
    exact solveRaw_exact raw

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) solveRaw_poly
    SemanticMinorityGuards.solve_poly ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq
  intro f
  cases raw : solveRaw f <;> simp [solve,raw]

theorem capEscape_decided : decode capEscape = some sixCycle ∧ solveRaw capEscape = some true ∧
    solve capEscape = some true := by decide

end CanonicalResidual.ConflictTransversal

#print axioms CanonicalResidual.ConflictTransversal.decode_exact
#print axioms CanonicalResidual.ConflictTransversal.solve_exact
#print axioms CanonicalResidual.ConflictTransversal.solve_poly
#print axioms CanonicalResidual.ConflictTransversal.capEscape_decided
