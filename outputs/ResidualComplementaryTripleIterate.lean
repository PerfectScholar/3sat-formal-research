import ResidualComplementaryTripleNative
import ResidualTransversalOrientationNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! Saturate the contraction without increasing the encoded input length. -/
namespace CanonicalResidual.ComplementaryTriple

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem ordered_partition (k : Anchor) (f : CNF Nat) :
    (remainder k f ++ f.filter (touches k)).Perm f :=
  List.perm_append_comm.trans (List.filter_append_perm (touches k) f)

private theorem crossing_sublist (k : Anchor) (f : CNF Nat) :
    List.Sublist (crossing k f) (f.filter (touches k)) := by
  have test : (fun r => touches k r && !sealed k r) = (fun r => !sealed k r && touches k r) :=
    funext (fun _ => Bool.and_comm ..)
  rw [crossing,test,← List.filter_filter]
  exact List.filter_sublist ..

private theorem picked_outer {k : Anchor} {r : Clause Nat} (valid : linkOK k r = true) : (readLink k r).1 ∈ r := by
  have one : (outerLits k r).length = 1 := by
    simp only [linkOK,Bool.and_eq_true,beq_iff_eq] at valid
    exact valid.1.2
  cases out : outerLits k r with
  | nil => simp [out] at one
  | cons l ls =>
    have used : l ∈ outerLits k r := by simp [out]
    have seen : l ∈ r := (List.mem_filter.mp used).1
    simpa [readLink,out,getLit] using seen

theorem tryContract_decreases {f g : CNF Nat} (hit : tryContract f = some g) : g.length + 2 ≤ f.length := by
  obtain ⟨k,ok,rfl⟩ := tryContract_cert hit
  simp only [ready,Bool.and_eq_true,beq_iff_eq] at ok
  have source := (ordered_partition k f).length_eq
  have sub := (crossing_sublist k f).length_le
  have output : (contract k f).length ≤ (remainder k f).length + 1 := by
    unfold contract
    dsimp only
    split <;> simp
  simp only [List.length_append] at source
  omega

private theorem enc_perm {f g : CNF Nat} (perm : f.Perm g) : (encCNF f).length = (encCNF g).length := by
  change ((encList encRow) f).length = ((encList encRow) g).length
  rw [length_encList,length_encList]
  exact (perm.map _).sum_eq

theorem tryContract_length_le {f g : CNF Nat} (hit : tryContract f = some g) : (encCNF g).length ≤ (encCNF f).length := by
  obtain ⟨k,ok,rfl⟩ := tryContract_cert hit
  simp only [ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨width,checks⟩ := And.intro ok.1.2 ok.2
  obtain ⟨p,q,r,rows⟩ := ConflictTransversal.Squares.triple_of_length width
  have source := enc_perm (ordered_partition k f)
  have sub := length_encList_sublist encRow
    ((List.Sublist.refl (remainder k f)).append (crossing_sublist k f))
  have budget : (encCNF (remainder k f ++ [p,q,r])).length ≤ (encCNF f).length := by
    rw [← rows]
    exact sub.trans_eq source
  let x := readLink k p
  let y := readLink k q
  let z := readLink k r
  have spend (row : Clause Nat) (present : row ∈ crossing k f) :
      2 * (encLit (readLink k row).1).length + 1 ≤ (encRow row).length := by
    have sub := List.singleton_sublist.mpr (picked_outer (checks row present))
    simpa [length_encList] using length_encList_sublist encLit sub
  have a := spend p (by simp [rows])
  have b := spend q (by simp [rows])
  have c := spend r (by simp [rows])
  have rowBound : (encRow [x.1,y.1,z.1]).length ≤ (encRow p).length + (encRow q).length + (encRow r).length := by
    change 2 * (encLit x.1).length + 1 ≤ (encRow p).length at a
    change 2 * (encLit y.1).length + 1 ≤ (encRow q).length at b
    change 2 * (encLit z.1).length + 1 ≤ (encRow r).length at c
    change ((encList encLit) [x.1,y.1,z.1]).length ≤ _
    rw [length_encList]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  change ((encList encRow) (remainder k f ++ [p,q,r])).length ≤ _ at budget
  rw [encList_append,List.length_append,length_encList encRow [p,q,r]] at budget
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at budget
  rw [contract,rows]
  change ((encList encRow) (if extension x.2 y.2 z.2 false false false then remainder k f else
    [x.1,y.1,z.1] :: remainder k f)).length ≤ _
  split
  · omega
  · rw [encList_cons,List.length_append,length_frame]
    omega

def step (f : CNF Nat) : CNF Nat := (tryContract f).getD f

theorem step_length_le (f : CNF Nat) : (encCNF (step f)).length ≤ (encCNF f).length := by
  cases h : tryContract f with
  | none => simp [step,h]
  | some g => simpa [step,h] using tryContract_length_le h

theorem step_exact (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : tryContract f with
  | none => simp [step,h]
  | some g => simpa [step,h] using tryContract_exact h

theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) g => g) tryContract_poly id' (snd encCNF encCNF)
  apply run.of_enc_eq
  intro f
  cases h : tryContract f <;> simp [step,h]

def finish (f : CNF Nat) : CNF Nat := (step^[f.length]) f

theorem finish_fixed (f : CNF Nat) : tryContract (finish f) = none := by
  have bounded (n : Nat) (g : CNF Nat) (enough : g.length ≤ n) : tryContract ((step^[n]) g) = none := by
    induction n generalizing g with
    | zero =>
      cases h : tryContract g with
      | none => exact h
      | some out => have strict := tryContract_decreases h; omega
    | succ n ih =>
      cases h : tryContract g with
      | none =>
        have same : step g = g := by simp [step,h]
        simpa only [Function.iterate_fixed same] using h
      | some out =>
        have short := tryContract_decreases h
        rw [Function.iterate_succ_apply,show step g = out by simp [step,h]]
        exact ih out (by omega)
  exact bounded f.length f le_rfl

theorem finish_exact (f : CNF Nat) : (finish f).Satisfiable ↔ f.Satisfiable := by
  have allSteps (n : Nat) : ((step^[n]) f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact allSteps f.length

theorem finish_poly : ComputableInPolyTime finish encCNF encCNF :=
  iterate_of_bounded_growth (length_list encRow) id' step_poly (growth := 0)
    (fun state => by simpa only [Nat.add_zero] using step_length_le state)

def solve (f : CNF Nat) : Option Bool := ConflictTransversal.Orientation.solve (finish f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (ConflictTransversal.Orientation.solve_exact hit).trans (finish_exact f)

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) :=
  ConflictTransversal.Orientation.solve_poly.comp finish_poly

theorem finish_two_templates : finish (intact ++ shifted.map (List.map (fun l => (l.1 + 6,l.2)))) =
    [[(3,true),(4,false),(5,true)]] := by decide

end CanonicalResidual.ComplementaryTriple

#print axioms CanonicalResidual.ComplementaryTriple.tryContract_length_le
#print axioms CanonicalResidual.ComplementaryTriple.finish_fixed
#print axioms CanonicalResidual.ComplementaryTriple.finish_exact
#print axioms CanonicalResidual.ComplementaryTriple.finish_poly
#print axioms CanonicalResidual.ComplementaryTriple.solve_exact
#print axioms CanonicalResidual.ComplementaryTriple.solve_poly
#print axioms CanonicalResidual.ComplementaryTriple.finish_two_templates
