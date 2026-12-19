import ResidualLinearPivotUnitBinary

namespace CanonicalResidual.LinearPivotUnitBinary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ProjectionWidth ProjectionWidth.RelativeBorder
open PhaseSubclause (removeLiteral)

def select (p : CNF Nat × Row) : Option Lit := p.2.find? fun l => refutes (p,l)

def shorten (f : CNF Nat) (r : Row) : Row :=
  if r.length == 3 then
    (select (incident (f,r),r)).elim r (removeLiteral r)
  else r

theorem shorten_sublist (f : CNF Nat) (r : Row) : (shorten f r).Sublist r := by
  unfold shorten
  split
  · cases select (incident (f,r),r)
    · exact List.Sublist.refl _
    · exact List.filter_sublist
  · exact List.Sublist.refl _

private theorem shorten_sound {f : CNF Nat} {r : Row} (fromF : r ∈ f) {a : Nat → Bool} (yes : f.eval a = true) :
    (shorten f r).eval a = true := by
  have original := (CNF.eval_eq_true_iff ..).mp yes r fromF
  unfold shorten
  split
  · cases chosen : select (incident (f,r),r) with
    | none => exact original
    | some l =>
      have no := List.find?_some (p := fun q => refutes ((incident (f,r),r),q)) chosen
      exact refutes_imp_body fromF (List.mem_of_find?_eq_some chosen) no yes
  · exact original

def sweep (f : CNF Nat) : CNF Nat := f.map (shorten f)

theorem sweep_eval (f : CNF Nat) (a : Nat → Bool) : (sweep f).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro new r old
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp (new _ (List.mem_map_of_mem old))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(shorten_sublist f r).subset used,on⟩
  · intro model r picked
    obtain ⟨s,used,rfl⟩ := List.mem_map.mp picked
    exact shorten_sound used ((CNF.eval_eq_true_iff ..).mpr model)

theorem sweep_sat (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := exists_congr (sweep_eval f)

private theorem shorten_bits (f : CNF Nat) (r : Row) :
    (BatchBinary.encRow (shorten f r)).length ≤ (BatchBinary.encRow r).length :=
  length_encList_sublist BatchBinary.encLit (shorten_sublist f r)

theorem sweep_bits (f : CNF Nat) : Minimum.bits (sweep f) ≤ Minimum.bits f :=
  length_encList_map_le BatchBinary.encRow BatchBinary.encRow (fun r _ => shorten_bits f r)

theorem sweep_decreases {f : CNF Nat} (changed : sweep f ≠ f) : Minimum.bits (sweep f) < Minimum.bits f := by
  have different : ∃ r ∈ f, shorten f r ≠ r := by
    by_contra none
    apply changed
    have same : ∀ r ∈ f, shorten f r = id r := fun r hr => Classical.byContradiction (fun no => none ⟨r,hr,no⟩)
    exact (List.map_congr_left same).trans (List.map_id f)
  obtain ⟨r,used,no⟩ := different
  exact Learn.map_bits_strict BatchBinary.encRow (fun s _ => shorten_bits f s)
    ⟨r,used,Learn.sublist_bits_strict BatchBinary.encLit (shorten_sublist f r) no⟩

theorem shorten_reacts {f : CNF Nat} {r : Row} (three : r.length = 3) {p : Lit} (inRow : p ∈ r)
    (checked : refutes ((incident (f,r),r),p) = true) : (shorten f r).length < r.length := by
  have exactWidth : (r.length == 3) = true := beq_iff_eq.mpr three
  rw [shorten,ite_eq_left exactWidth]
  cases chosen : select (incident (f,r),r) with
  | none =>
    have no := List.find?_eq_none.mp chosen p inRow
    rw [checked] at no
    contradiction
  | some l =>
    have used := List.mem_of_find?_eq_some chosen
    have sub : (removeLiteral r l).Sublist r := List.filter_sublist
    exact lt_of_le_of_ne sub.length_le (fun h =>
      (by simp [removeLiteral] : l ∉ removeLiteral r l) ((sub.eq_of_length h).symm ▸ used))

theorem covering_refutes_exact {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Row} (used : r ∈ f)
    {p : Lit} (pivot : p ∈ r) (distinct : ((pins (r,p)).map Prod.fst).Nodup)
    (covers : ∀ s ∈ f, touches (r,s) = true) :
    refutes ((incident (f,r),r),p) = true ↔ ∀ a : Nat → Bool, f.eval a = true → (removeLiteral r p).eval a = true := by
  refine ⟨fun no _ yes => refutes_imp_body used pivot no yes,?_⟩
  intro entails
  have allRows : incident (f,r) = f := List.filter_eq_self.mpr covers
  have board : HornHull.binaryPart (f.restrictList (pins (r,p))) = f.restrictList (pins (r,p)) := by
    apply List.filter_eq_self.mpr
    intro d hd
    have kept : d ∈ (incident (f,r)).restrictList (pins (r,p)) := allRows.symm ▸ hd
    exact decide_eq_true (incident_binary_on_linear shape used pivot kept).le
  dsimp only [refutes,ClauseRefutation.refutes]
  rw [allRows,board,Bool.not_eq_true',Bool.eq_false_iff]
  intro present
  obtain ⟨_,has⟩ := (TwoSAT.solve_eq_true_iff_mem _).mp present
  obtain ⟨a,assign,model⟩ := (CNF.satisfiable_restrictList_iff f distinct).mp has
  obtain ⟨l,inBody,on⟩ := (Clause.eval_eq_true_iff ..).mp (entails a model)
  have off := assign (Unate.flip l) (List.mem_cons.mpr (.inr (List.mem_map_of_mem inBody)))
  exact ((BinaryClauseMinimum.negated_value a l).mp off) on

end CanonicalResidual.LinearPivotUnitBinary
