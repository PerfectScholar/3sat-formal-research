import ResidualHornOrientation
import ResidualPhaseAffineProjection

/-! Retain wide visible parity offsets while compiling at most two hidden affine occurrences per row. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity
open HornBlock (assemble)
open AffineRows (Eqn Equations)

abbrev Query := (Equations × CNF Nat) × List Nat

def inside (hs : List Nat) (e : Eqn) : List Nat := e.vars.filter hs.contains

def offset (hs : List Nat) (a : Assignment) (e : Eqn) : Bool :=
  e.rhs + ((e.vars.filter fun v => !hs.contains v).map a).sum

def conditionEquation (hs : List Nat) (a : Assignment) (e : Eqn) : Eqn := ⟨inside hs e,offset hs a e⟩

def linkRows : List Nat → Bool → CNF Nat
  | [], b => if b then [[]] else []
  | [x], b => [[(x,b)]]
  | [x,y], b => [[(x,false),(y,!b)],[(x,true),(y,b)]]
  | _ :: _ :: _ :: _, _ => []

def affinePart (hs : List Nat) (a : Assignment) (e : Eqn) : CNF Nat := linkRows (inside hs e) (offset hs a e)

def fits (q : Query) : Bool := q.1.1.all fun e => decide ((inside q.2 e).length ≤ 2)

def combined (q : Query) (a : Assignment) : CNF Nat :=
  HornBlock.residual (q.1.2,q.2) a ++ q.1.1.flatMap (affinePart q.2 a)

def original (q : Query) (a : Assignment) : Bool := AffineRows.test q.1.1 a && q.1.2.eval a

theorem fits_iff {q : Query} : fits q = true ↔ ∀ e ∈ q.1.1, (inside q.2 e).length ≤ 2 := by
  simp [fits]

theorem linkRows_exact (vs : List Nat) (width : vs.length ≤ 2) (rhs : Bool) (b : Assignment) :
    (linkRows vs rhs).eval b = true ↔ (vs.map b).sum = rhs := by
  rcases vs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · cases rhs <;> simp [linkRows,Bool.zero_eq_false]
  · cases rhs <;> cases hv : b x <;>
      simp [linkRows,Literal.eval,hv,Bool.zero_eq_false,Bool.add_eq_xor]
  · cases rhs <;> cases hx : b x <;> cases hy : b y <;>
      simp [linkRows,Literal.eval,hx,hy,Bool.zero_eq_false,Bool.add_eq_xor]
  · simp at width

private theorem partition_sum (hs : List Nat) (a b : Assignment) (vs : List Nat) :
    (vs.map (assemble hs a b)).sum = ((vs.filter hs.contains).map b).sum +
      ((vs.filter fun v => !hs.contains v).map a).sum := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    have seen : hs.contains v = true ↔ v ∈ hs := List.contains_iff_mem
    cases front : hs.contains v
    · have off : v ∉ hs := fun h => Bool.noConfusion (front.symm.trans (List.contains_iff_mem.mpr h))
      simp only [List.map_cons,List.sum_cons,ih,List.filter_cons,front,Bool.not_false,ite_true,assemble,
        ite_eq_right off]
      ac_rfl
    · have on := seen.mp front
      simp only [List.map_cons,List.sum_cons,ih,List.filter_cons,front,Bool.not_true,ite_true,assemble,
        ite_eq_left on]
      ac_rfl

theorem conditionEquation_exact (hs : List Nat) (a b : Assignment) (e : Eqn) :
    (conditionEquation hs a e).Holds b ↔ e.Holds (assemble hs a b) := by
  unfold conditionEquation AffineEquation.Holds offset
  dsimp only
  rw [partition_sum]
  change ((inside hs e).map b).sum = _ ↔ ((inside hs e).map b).sum + _ = _
  generalize ((inside hs e).map b).sum = x
  generalize ((e.vars.filter fun v => !hs.contains v).map a).sum = y
  cases e.rhs <;> cases x <;> cases y <;> decide

theorem affinePart_exact {hs : List Nat} {e : Eqn} (width : (inside hs e).length ≤ 2) (a b : Assignment) :
    (affinePart hs a e).eval b = true ↔ e.Holds (assemble hs a b) :=
  (linkRows_exact _ width _ _).trans (conditionEquation_exact hs a b e)

theorem combined_exact {q : Query} (width : fits q = true) (a b : Assignment) :
    (combined q a).eval b = true ↔ original q (assemble q.2 a b) = true := by
  simp only [combined,original,CNF.eval_append,Bool.and_eq_true,
    HornBlock.residual_exact,AffineRows.test_exact,AffineSystem.Holds]
  have h : CNF.eval b (q.1.1.flatMap (affinePart q.2 a)) = true ↔ ∀ e ∈ q.1.1, e.Holds (assemble q.2 a b) := by
    simp only [CNF.eval_eq_true_iff,List.forall_mem_flatMap]
    exact forall_congr' fun e => forall_congr' fun he => by
      simpa only [CNF.eval_eq_true_iff] using affinePart_exact (fits_iff.mp width e he) a b
  rw [h,and_comm]

theorem combined_sat {q : Query} (width : fits q = true) (a : Assignment) :
    (combined q a).Satisfiable ↔ project (original q) q.2 a = true := by
  rw [project_exact]
  constructor
  · rintro ⟨b,model⟩
    exact ⟨assemble q.2 a b,HornBlock.agreement q.2 a b,(combined_exact width a b).mp model⟩
  · rintro ⟨b,agrees,model⟩
    have eq : assemble q.2 a b = b := by
      funext v
      by_cases hv : v ∈ q.2
      · simp [assemble,hv]
      · simpa [assemble,hv] using (agrees v hv).symm
    exact ⟨b,(combined_exact width a b).mpr (eq.symm ▸ model)⟩

theorem linkRows_count (ns : List Nat) (rhs : Bool) : (linkRows ns rhs).length ≤ 2 := by
  rcases ns with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> cases rhs <;> simp [linkRows]

theorem combined_count (q : Query) (a : Assignment) :
    (combined q a).length ≤ q.1.2.length + 2 * q.1.1.length := by
  have perRow (rows : Equations) : (rows.flatMap (affinePart q.2 a)).length ≤ 2 * rows.length := by
    induction rows with
    | nil => simp
    | cons e rest ih =>
      have one := linkRows_count (inside q.2 e) (offset q.2 a e)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      change (affinePart q.2 a e).length ≤ 2 at one
      omega
  have base : (HornBlock.residual (q.1.2,q.2) a).length ≤ q.1.2.length := by
    simp only [HornBlock.residual,List.length_map]
    exact List.length_filter_le _ _
  simpa only [combined,List.length_append] using Nat.add_le_add base (perRow q.1.1)

def evaluate (p : Query × TernaryTable.Sample) : Option Bool :=
  if fits p.1 then HornBlock.Orientation.decideHorn (combined p.1 (TernaryTable.assignment p.2)) else none

theorem evaluate_spec (q : Query) (xs : TernaryTable.Sample) (b : Bool) :
    evaluate (q,xs) = some b ↔ fits q = true ∧
      HornBlock.Orientation.Renamable (combined q (TernaryTable.assignment xs)) ∧
      b = project (original q) q.2 (TernaryTable.assignment xs) := by
  unfold evaluate
  dsimp only
  split
  · rename_i width
    rw [HornBlock.Orientation.decideHorn_spec,combined_sat width,← Bool.eq_iff_iff]
    simp [width]
  · rename_i miss
    simp [miss]

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.affinePart_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.combined_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluate_spec
