import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionXorAntichain
import ResidualHornPairNative

/-! Use the matching of complementary pairs as one substitution across an arbitrary CNF context. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedPropagationSubstitution (Substitution rewrite)

def disjointXorCNF (n : Nat) : CNF Nat :=
  (disjointXorProblem n).clauses.map (disjointXorProblem n).rows

theorem disjointXorCNF_exact (n : Nat) (a : Assignment) :
    (disjointXorCNF n).eval a = true ↔ ∀ i : Fin n, a (n+i.val) = !(a i.val) := by
  have same : stitch (disjointDone n) a a = a := by
    funext v
    simp [stitch]
  rw [← disjointXor_suffix_exact n a a,same,CNF.eval_eq_true_iff]
  constructor
  · intro good i
    exact good _ (List.mem_map.mpr ⟨i,(disjointXorProblem n).allClauses i,rfl⟩)
  · intro good row used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact good i

def xorSubstitution (n : Nat) : Substitution Nat :=
  fun v => if v < n then (n+v,true) else (v,false)

private theorem xor_restore_above (n : Nat) (a : Assignment) {v : Nat} (outside : n ≤ v) :
    SignedPropagationSubstitution.restore (xorSubstitution n) a v = a v := by
  simp [SignedPropagationSubstitution.restore,xorSubstitution,Nat.not_lt_of_ge outside,
    SignedPropagationSubstitution.signedValue]

private theorem xor_restore_below (n : Nat) (a : Assignment) {v : Nat} (inside : v < n) :
    SignedPropagationSubstitution.restore (xorSubstitution n) a v = !(a (n+v)) := by
  simp [SignedPropagationSubstitution.restore,xorSubstitution,inside,SignedPropagationSubstitution.signedValue]

theorem xor_restore_is_model (n : Nat) (a : Assignment) :
    (disjointXorCNF n).eval (SignedPropagationSubstitution.restore (xorSubstitution n) a) = true := by
  apply (disjointXorCNF_exact n _).mpr
  intro i
  rw [xor_restore_above n a (by omega),xor_restore_below n a i.isLt,Bool.not_not]

theorem xor_restore_unique (n : Nat) (a outside : Assignment)
    (satisfies : (disjointXorCNF n).eval a = true) (agrees : ∀ v, n ≤ v → a v = outside v) :
    SignedPropagationSubstitution.restore (xorSubstitution n) outside = a := by
  funext v
  by_cases inside : v < n
  · have forced := (disjointXorCNF_exact n a).mp satisfies ⟨v,inside⟩
    change a (n+v) = !(a v) at forced
    rw [xor_restore_below n outside inside,← agrees (n+v) (by omega),forced,Bool.not_not]
  · have above := Nat.le_of_not_gt inside
    rw [xor_restore_above n outside above,agrees v above]

def xorProject (n : Nat) (context : CNF Nat) : CNF Nat := rewrite (xorSubstitution n) context

theorem xorProject_exact (n : Nat) (context : CNF Nat) (outside : Assignment) :
    (xorProject n context).eval outside = true ↔
      ∃ a : Assignment, (∀ v, n ≤ v → a v = outside v) ∧
        (disjointXorCNF n ++ context).eval a = true := by
  simp only [xorProject,SignedPropagationSubstitution.rewrite_eval,CNF.eval_append,Bool.and_eq_true]
  constructor
  · intro keep
    exact ⟨SignedPropagationSubstitution.restore (xorSubstitution n) outside,fun _ above => xor_restore_above n outside above,
      xor_restore_is_model n outside,keep⟩
  · rintro ⟨a,agrees,pairs,keep⟩
    rwa [xor_restore_unique n a outside pairs agrees]

theorem xorProject_sat (n : Nat) (context : CNF Nat) :
    (xorProject n context).Satisfiable ↔ (disjointXorCNF n ++ context).Satisfiable := by
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨a,_,sat⟩ := (xorProject_exact n context z).mp ok
    exact ⟨a,sat⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,(xorProject_exact n context a).mpr ⟨a,fun _ _ => rfl,sat⟩⟩

theorem xorProject_scope (n : Nat) (context : CNF Nat) {v : Nat}
    (used : v ∈ (xorProject n context).vars) : n ≤ v := by
  obtain ⟨row,kept,polarity,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨orig,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp kept).1
  obtain ⟨initial,_,eq⟩ := List.mem_map.mp lit
  have after : (xorSubstitution n initial.1).1 = v := congrArg Prod.fst eq
  rw [← after]
  by_cases before : initial.1 < n
  · simp [xorSubstitution,before]
  · simpa [xorSubstitution,before] using Nat.le_of_not_gt before

theorem xorProject_size (n : Nat) (context : CNF Nat) :
    (xorProject n context).length ≤ context.length :=
  SignedPropagationSubstitution.rewrite_length _ _

theorem xorProject_width (n width : Nat) (context : CNF Nat) (bounded : ∀ c ∈ context, c.length ≤ width) :
    ∀ c ∈ xorProject n context, c.length ≤ width :=
  SignedPropagationSubstitution.rewrite_width _ _ _ bounded

theorem xorProject_own_constraints (n : Nat) : xorProject n (disjointXorCNF n) = [] := by
  unfold xorProject SignedPropagationSubstitution.rewrite
  apply List.filter_eq_nil_iff.mpr
  intro row used
  obtain ⟨old,oldIn,rfl⟩ := List.mem_map.mp used
  obtain ⟨⟨i,bit⟩,_,rfl⟩ := List.mem_map.mp oldIn
  have high : ¬ n+i.val < n := by omega
  cases bit <;> simp [disjointXorProblem,xorSubstitution,i.isLt,high,
    SignedPropagationSubstitution.rename,SignedPropagationSubstitution.signedValue,
    SignedPropagationSubstitution.tautology,PropagationRepair.opposite]

theorem xorProject_drop_constraints (n : Nat) (context : CNF Nat) :
    xorProject n (disjointXorCNF n ++ context) = xorProject n context := by
  have distribute : xorProject n (disjointXorCNF n ++ context) =
      xorProject n (disjointXorCNF n) ++ xorProject n context := by
    simp only [xorProject,SignedPropagationSubstitution.rewrite,List.map_append,List.filter_append]
  rw [distribute,xorProject_own_constraints,List.nil_append]

private theorem xorRename_poly :
    ComputableInPolyTime (fun p : Nat × Literal Nat => SignedPropagationSubstitution.rename (xorSubstitution p.1) p.2)
      (encPair encNat BatchBinary.encLit) BatchBinary.encLit := by
  let n := fst encNat BatchBinary.encLit
  let lit := snd encNat BatchBinary.encLit
  have earlier := binary_lt' lit.fst' n
  have renamed := (binary_add' n lit.fst').prod (bool_not.comp lit.snd')
  refine (earlier.ite renamed lit).of_enc_eq ?_
  intro p
  by_cases inside : p.2.1 < p.1 <;>
    simp [SignedPropagationSubstitution.rename,xorSubstitution,SignedPropagationSubstitution.signedValue,inside]

set_option maxHeartbeats 1000000 in
private theorem xorRename_row_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat =>
      p.2.map (SignedPropagationSubstitution.rename (xorSubstitution p.1)))
      (encPair encNat BatchBinary.encRow) BatchBinary.encRow := by
  exact mapWith (encP := encNat) (encA := BatchBinary.encLit) (encB := BatchBinary.encLit)
    (encIn := encPair encNat BatchBinary.encRow) xorRename_poly
    (fst encNat BatchBinary.encRow) (snd encNat BatchBinary.encRow)

set_option maxHeartbeats 1000000 in
theorem xorProject_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => xorProject p.1 p.2)
    (encPair encNat encCNF) encCNF := by
  let row := BatchBinary.encRow
  have renamed := mapWith (encP := encNat) (encA := row) (encB := row) (encIn := encPair encNat encCNF)
    xorRename_row_poly (fst encNat encCNF) (snd encNat encCNF)
  have keep : ComputableInPolyTime (fun f : CNF Nat => f.filter (fun c => !SignedPropagationSubstitution.tautology c))
      encCNF encCNF := filter (bool_not.comp CanonicalResidual.HornPair.tautology_poly)
  exact (keep.comp renamed).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.xorProject_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.xorProject_poly
