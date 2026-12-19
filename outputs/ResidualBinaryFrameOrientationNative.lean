import ResidualBinaryFrameOrientation

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.Orientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary)
open PhaseJoin.AffineClauseVolume (Satisfiable)

private abbrev G := XORSAT.encoding
private abbrev V := encNames
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := PhaseJoin.AffineRows.encEqn
private abbrev S := encPair G encCNF
private abbrev E := encPair encNat encNat
private abbrev T := ConflictTransversal.encInstance encNat
private abbrev W := encList V
private abbrev O := encOption encBool

theorem readEdge_poly : ComputableInPolyTime readEdge R E := by
  let head := headD (encA := L) (encL := R) (0,false)
  exact head.fst'.prod (head.comp (listTail L)).fst'

theorem graph_poly : ComputableInPolyTime graph S T := by
  have vars : ComputableInPolyTime (AffineEquation.vars (V := Nat)) Q V :=
    encAffineEquation_vars_polyTime encNat id'
  exact ((map vars).comp (fst G encCNF)).prod ((map readEdge_poly).comp (snd G encCNF))

private theorem oddTriple_poly : ComputableInPolyTime oddTriple Q encBool := by
  have names := encAffineEquation_vars_polyTime encNat (id' (encIn := Q))
  have value := encAffineEquation_rhs_polyTime encNat (id' (encIn := Q))
  exact bool_and' (decide_eq' ((length_list encNat).comp names) (const (encOut := encUnary) 3)) value

private theorem negativePair_poly : ComputableInPolyTime negativePair R encBool := by
  have exactTwo := decide_eq' (length_list L) (const (encOut := encUnary) 2)
  have sign : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => !p.2.2)
      (encPair R L) encBool := bool_not.comp (snd R L).snd'
  have negative := allWithInput (test := fun (_ : Clause Nat) l => !l.2) (id' (encIn := R))
    sign
  exact bool_and' exactTwo negative

private theorem partition_poly : ComputableInPolyTime partition T encBool := by
  let names := (flatten encNat).comp (fst W (encList E))
  let size := length_list encNat
  exact decide_eq' (size.comp ((AutarkyProfile.dedup_poly encNat).comp names)) (size.comp names)

theorem ready_poly : ComputableInPolyTime ready S encBool := by
  have triple := allWithInput (test := fun (_ : State) e => oddTriple e) (fst G encCNF)
    (oddTriple_poly.comp (snd S Q))
  have denied := allWithInput (test := fun (_ : State) r => negativePair r) (snd G encCNF)
    (negativePair_poly.comp (snd S R))
  exact bool_and' (bool_and' triple (partition_poly.comp graph_poly)) denied

theorem solve_poly : ComputableInPolyTime solve S O :=
  ready_poly.ite (ConflictTransversal.Orientation.tryGraph_poly.comp graph_poly) (const none)

def dedupBoard (s : State) : State := (s.1.dedup,s.2)

theorem dedupBoard_sat (s : State) : Satisfiable (dedupBoard s) ↔ Satisfiable s := by
  unfold Satisfiable dedupBoard
  simp only [AffineSystem.Holds,List.mem_dedup]

theorem dedupBoard_poly : ComputableInPolyTime dedupBoard S S :=
  ((AutarkyProfile.dedup_poly Q).comp (fst G encCNF)).prod (snd G encCNF)

def solveShared (s : State) : Option Bool := if s.2.all binary then solve (dedupBoard (trim s)) else none

theorem solveShared_exact {s : State} {b : Bool} (found : solveShared s = some b) : b = true ↔ Satisfiable s := by
  by_cases check : s.2.all binary = true
  · have width : ∀ r ∈ s.2, r.length ≤ 2 := fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp check r hr)
    exact (solve_exact (by simpa [solveShared,check] using found)).trans
      ((dedupBoard_sat (trim s)).trans (trim_sat width))
  · simp [solveShared,check] at found

theorem solveShared_poly : ComputableInPolyTime solveShared S O := by
  have width := allWithInput (test := fun (_ : State) r => binary r) (snd G encCNF)
    (unary_le' ((length_list L).comp (snd S R)) (const (encOut := encUnary) 2))
  exact width.ite (solve_poly.comp (dedupBoard_poly.comp trim_poly)) (const none)

def decideCNF (fallbackCap : Nat) (f : CNF Nat) : Option Bool :=
  match solveShared (AffineAbsorption.reduce (f,[])) with
  | some b => some b
  | none => SharedProjection.decideCNF fallbackCap f

theorem decideCNF_exact {fallbackCap : Nat} {f : CNF Nat} {b : Bool} (found : decideCNF fallbackCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases fresh : solveShared (AffineAbsorption.reduce (f,[])) with
  | none => exact SharedProjection.decideCNF_exact (by simpa [decideCNF,fresh] using found)
  | some c =>
    have equal : c = b := by simpa [decideCNF,fresh] using found
    subst b
    exact (solveShared_exact fresh).trans (by
      simpa [Satisfiable] using (AffineAbsorption.reduce_context (f,[]) [] (by
        intro v hv
        simp [CNF.mem_vars] at hv)))

theorem decideCNF_retains {fallbackCap : Nat} {f : CNF Nat} {b : Bool}
    (old : SharedProjection.decideCNF fallbackCap f = some b) : decideCNF fallbackCap f = some b := by
  cases fresh : solveShared (AffineAbsorption.reduce (f,[])) with
  | none => simp [decideCNF,fresh,old]
  | some c =>
    have answer : decideCNF fallbackCap f = some c := by simp [decideCNF,fresh]
    have same := (decideCNF_exact answer).trans (SharedProjection.decideCNF_exact old).symm
    rw [answer,Bool.eq_iff_iff.mpr same]

theorem decideCNF_poly (fallbackCap : Nat) : ComputableInPolyTime (decideCNF fallbackCap) encCNF O := by
  have state := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := V) []))
  have fresh := ComputableInPolyTime.comp (encIn := encCNF) (encMid := S) (encOut := O) solveShared_poly state
  have dispatch := optionElimWithInput (encC := O) (body := fun (_ : CNF Nat) b => some b)
    fresh (SharedProjection.decideCNF_poly fallbackCap) ((optionSome encBool).comp (snd encCNF encBool))
  exact dispatch.of_enc_eq
    (fun f => by cases answer : solveShared (AffineAbsorption.reduce (f,[])) <;> simp [decideCNF,answer])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.Orientation
