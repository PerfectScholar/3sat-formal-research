import ResidualPhaseSparseResolution
import ResidualSinglePairPivotNative

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Sparse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def resource (s : Split) : Nat :=
  (encSplit s).length + 8 * (leftCount s * (encCNF s.1.1).length)

private theorem append_bits (f g : CNF Nat) :
    (encCNF (f ++ g)).length = (encCNF f).length + (encCNF g).length := by
  change (encList BatchBinary.encRow (f ++ g)).length = _
  rw [encList_append,List.length_append]
  rfl

private theorem branches_bits (p : Query) (fs : List (CNF Nat))
    (ok : ∀ f ∈ fs, SinglePairPivot.eligible (branch p f) = true) :
    (encPhases (fs.map (BoundedPivot.output ∘ branch p))).length ≤
      (encPhases fs).length + 2 * (fs.length * (encCNF (header p).1).length) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have first := SinglePairPivot.output_encoding (branch p f) (ok f List.mem_cons_self)
    change (encCNF (BoundedPivot.output (branch p f))).length ≤ (encCNF ((header p).1 ++ f)).length at first
    rw [append_bits] at first
    have tail := ih (fun g hg => ok g (List.mem_cons_of_mem _ hg))
    simp only [encPhases,List.map_cons,encList_cons,List.length_append,length_frame,List.length_cons,
      Function.comp_def] at tail ⊢
    rw [Nat.succ_mul fs.length]
    omega

private theorem groups_bits (p : Query) (gs : List Group)
    (ok : ∀ g ∈ gs, ∀ f ∈ g.1, SinglePairPivot.eligible (branch p f) = true) :
    (encGroups (gs.map fun g => (g.1.map (BoundedPivot.output ∘ branch p),g.2))).length ≤
      (encGroups gs).length + 8 * ((gs.map fun g => g.1.length).sum * (encCNF (header p).1).length) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have first := branches_bits p g.1 (ok g List.mem_cons_self)
    have tail := ih (fun h hh => ok h (List.mem_cons_of_mem _ hh))
    simp only [encGroups,List.map_cons,encList_cons,List.length_append,length_frame,length_encPair,
      List.sum_cons] at tail ⊢
    rw [Nat.add_mul]
    omega

theorem resolve_encoding {p : Query} (ok : admissible p = true) :
    (encSplit (resolve p)).length ≤ (encSplit p.1).length +
      8 * (leftCount p.1 * (encCNF (header p).1).length) := by
  have groups := groups_bits p p.1.2 (admissible_iff.mp ok).2
  have bits := Rectangle.slice_bits [p.2] p.1.1.1
  change (encCNF (header p).1).length + (encCNF (header p).2).length = (encCNF p.1.1.1).length at bits
  change _ ≤ (encGroups p.1.2).length + 8 * (leftCount p.1 * (encCNF (header p).1).length) at groups
  unfold resolve
  simp only [encSplit,encPairCNF,length_encPair]
  omega

theorem resolve_resource {p : Query} (ok : admissible p = true) : resource (resolve p) ≤ resource p.1 := by
  have raw := resolve_encoding ok
  have split := Rectangle.slice_bits [p.2] p.1.1.1
  change (encCNF (header p).1).length + (encCNF (header p).2).length = _ at split
  have booked := congrArg (fun n => leftCount p.1 * n) split
  change leftCount p.1 * ((encCNF (header p).1).length + (encCNF (header p).2).length) =
    leftCount p.1 * (encCNF p.1.1.1).length at booked
  rw [Nat.mul_add] at booked
  unfold resource
  rw [resolve_leftCount]
  change (encSplit (resolve p)).length + 8 * (leftCount p.1 * (encCNF (header p).2).length) ≤ _
  omega

theorem reduce_resource (s : Split) : resource (reduce s) ≤ resource s := by
  cases found : pick s with
  | none => simp [reduce,found]
  | some v => simpa [reduce,found] using resolve_resource (pick_spec found).2

theorem iterate_resource (s : Split) (n : Nat) : resource (reduce^[n] s) ≤ resource s := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (reduce_resource _).trans ih

theorem leftCount_le_bits (s : Split) : leftCount s ≤ (encSplit s).length := by
  have groups (gs : List Group) : (gs.map fun g => g.1.length).sum ≤ (encGroups gs).length := by
    induction gs with
    | nil => exact le_rfl
    | cons g gs ih =>
      have left := length_le_length_encList encCNF g.1
      simp only [encGroups,encPhases,List.map_cons,List.sum_cons,encList_cons,length_encPair,
        List.length_append,length_frame] at ih ⊢
      omega
  have h := groups s.2
  simp only [leftCount,encSplit,length_encPair]
  omega

theorem resource_bound (s : Split) :
    resource s ≤ (encSplit s).length + 8 * ((encSplit s).length * (encSplit s).length) := by
  have head : (encCNF s.1.1).length ≤ (encSplit s).length := by
    simp only [encSplit,encPairCNF,length_encPair]; omega
  unfold resource
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul (leftCount_le_bits s) head)) _

theorem prepare_size (s : Split) : (encSplit (prepare s)).length ≤ resource s :=
  (Nat.le_add_right ..).trans (iterate_resource s _)

end CanonicalResidual.PhaseJoin.Neighbourhood.Sparse

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.resolve_resource
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.prepare_size
