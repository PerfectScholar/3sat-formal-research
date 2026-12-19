import ResidualMonotoneSupportModels

namespace CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

open Cslib.Logic.PL
open MonotoneSynthesis (sides positions phases combinations_iff)

private theorem offer_numbered {k v q : Nat} {s : Bool} (inV : v ∈ positions s) (inQ : q ∈ phases k) :
    Atom.offer v q ∈ atoms k := by
  apply List.mem_append_left
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨v, ?_, List.mem_map_of_mem inQ⟩
  cases s
  · exact List.mem_append_left _ inV
  · exact List.mem_append_right _ inV

private theorem witness_numbered {k v w q : Nat} (inV : v ∈ positions false) (inW : w ∈ positions true)
    (inQ : q ∈ phases k) : Atom.witness v w q ∈ atoms k :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v, inV, List.mem_flatMap.mpr ⟨w, inW, List.mem_map_of_mem inQ⟩⟩))

private theorem guard_numbered {k : Nat} {s : Bool} {g : Pattern} {a : Atom}
    (listed : g ∈ guards k) (member : a ∈ Atom.choose s g :: (positions s).map (Atom.present s g)) :
    a ∈ atoms k :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, by cases s <;> decide,
    List.mem_flatMap.mpr ⟨g, listed, member⟩⟩)

theorem choose_numbered {k : Nat} {s : Bool} {g : Pattern} (listed : g ∈ guards k) :
    Atom.choose s g ∈ atoms k := guard_numbered listed (List.mem_cons_self ..)

private theorem present_numbered {k v : Nat} {s : Bool} {g : Pattern} (listed : g ∈ guards k)
    (inV : v ∈ positions s) : Atom.present s g v ∈ atoms k :=
  guard_numbered listed (List.mem_cons_of_mem _ (List.mem_map_of_mem inV))

theorem member_numbered {k : Nat} {r : Clause Atom} {l : Literal Atom}
    (used : r ∈ formula k) (present : l ∈ r) : l.1 ∈ atoms k := by
  simp only [formula, List.mem_append] at used
  rcases used with (((coverage | pins) | cap) | localRows)
  · obtain ⟨v, left, onLeft⟩ := List.mem_flatMap.mp coverage
    obtain ⟨w, right, onPair⟩ := List.mem_flatMap.mp onLeft
    rcases List.mem_append.mp onPair with implications | choice
    · obtain ⟨q, range, onQ⟩ := List.mem_flatMap.mp implications
      simp only [List.mem_cons, List.not_mem_nil, or_false] at onQ
      rcases onQ with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      · rcases present with rfl | rfl
        · exact witness_numbered left right range
        · exact offer_numbered left range
      · rcases present with rfl | rfl
        · exact witness_numbered left right range
        · exact offer_numbered right range
    · obtain rfl := List.mem_singleton.mp choice
      obtain ⟨q, range, rfl⟩ := List.mem_map.mp present
      exact witness_numbered left right range
  · rcases List.mem_append.mp pins with atOrigin | onHalf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at atOrigin
      have zero : 0 ∈ phases k := List.mem_range.mpr (Nat.two_pow_pos k)
      rcases atOrigin with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp present
      · exact offer_numbered (s := false) (by decide) zero
      · exact offer_numbered (s := true) (by decide) zero
      · exact offer_numbered (s := false) (by decide) zero
    · obtain ⟨v, hv, onV⟩ := List.mem_flatMap.mp onHalf
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp onV
      obtain rfl := List.mem_singleton.mp present
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      have small := List.mem_range.mp hi
      exact offer_numbered (s := false) (List.mem_range.mpr (by omega)) (List.mem_filter.mp hq).1
  · obtain ⟨s, _, onSide⟩ := List.mem_flatMap.mp cap
    obtain ⟨q, range, onQ⟩ := List.mem_flatMap.mp onSide
    obtain ⟨p, combo, rfl⟩ := List.mem_map.mp onQ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp present
    exact offer_numbered ((combinations_iff.mp combo).1.subset hv) range
  · obtain ⟨s, _, onSide⟩ := List.mem_flatMap.mp localRows
    simp only [sideClauses, List.mem_append] at onSide
    rcases onSide with ((byGuard | cuts) | opposite)
    · obtain ⟨g, listed, hg⟩ := List.mem_flatMap.mp byGuard
      rcases List.mem_append.mp hg with links | bounds
      · obtain ⟨v, hv, hl⟩ := List.mem_flatMap.mp links
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at present
        rcases present with rfl | rfl
        · exact offer_numbered hv (List.mem_filter.mp hq).1
        · exact present_numbered listed hv
      · obtain ⟨p, combo, rfl⟩ := List.mem_map.mp bounds
        rcases List.mem_cons.mp present with rfl | inP
        · exact choose_numbered listed
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp inP
          exact present_numbered listed ((combinations_iff.mp combo).1.subset hv)
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp cuts
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp present
      exact choose_numbered (List.mem_filter.mp hg).1
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp opposite
      have singleton (b : Bool) : [(x, b)] ∈ guards k :=
        guards_iff.mpr ⟨List.singleton_sublist.mpr hx, by simp, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl <;> exact choose_numbered (singleton _)

theorem atom_model_of_numbered {k} {a : Nat → Bool} (model : (numbered k).eval a = true) :
    (formula k).eval (fun v => a ((atoms k).idxOf v)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have listMem := List.mem_map_of_mem (f := fun (l : Clause Atom) =>
    l.map fun (a, sign) => ((atoms k).idxOf a, sign)) used
  obtain ⟨l, found, yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ listMem)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp found
  exact (Clause.eval_eq_true_iff ..).mpr ⟨w, hw, yes⟩

theorem numbered_iff_sat (k : Nat) : (numbered k).Satisfiable ↔ (formula k).Satisfiable := by
  constructor
  · rintro ⟨a, model⟩
    exact ⟨_, atom_model_of_numbered model⟩
  · rintro ⟨a, model⟩
    let b (i : Nat) := a (((atoms k)[i]?).getD (.offer 0 0))
    refine ⟨b, (CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨src, listed, rfl⟩ := List.mem_map.mp used
    obtain ⟨l, found, yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model src listed)
    have hi := List.idxOf_lt_length_of_mem (member_numbered listed found)
    have agrees : b ((atoms k).idxOf l.1) = a l.1 := by
      simp [b, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨((atoms k).idxOf l.1, l.2), List.mem_map_of_mem found, agrees.trans yes⟩

theorem checker_eval (k : Nat) (a : Nat → Bool) : (checkerFormula k).eval a = (numbered k).eval a := by
  have clause (c : Clause Nat) : (Std.Sat.CNF.Clause.ofLiterals c).eval a = Clause.eval a c := by
    rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff]
    simp [Std.Sat.CNF.Clause.eval, List.any_eq_true]
  unfold checkerFormula Std.Sat.CNF.eval
  rw [← Array.all_toList]
  simp [CNF.eval, List.all_map, Function.comp_def, clause]

theorem checker_iff_table (k : Nat) :
    (∃ a : Nat → Bool, (checkerFormula k).eval a = true) ↔ ∃ offer take support, Table k offer take support := by
  simp only [checker_eval]
  exact (numbered_iff_sat k).trans (formula_iff_table k)

end CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis.checker_iff_table
