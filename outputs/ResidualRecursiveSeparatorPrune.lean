import ResidualFourCubeRecursiveSeparatorNative
import ResidualRecursiveSeparatorConvergence
import ResidualRecursiveSeparatorDepthFamily

/-! Eliminate guards entailed by the binary background before searching for a separator. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open Guarded (Query)

def excludes (table : CNF Nat) (r : Clause Nat) : Bool :=
  BinaryAffine.blocked table (r.map Unate.flip)

def pruneImplied (q : Query) : Query :=
  let table := BinaryAffine.summary q.1 (Guarded.alphabet q)
  (q.1,q.2.1.filter (fun r => !excludes table r),q.2.2)

theorem excluded_exact {q : Query} {r : Clause Nat} (thin : Context.Binary q.1)
    (listed : r ∈ q.2.1) :
    excludes (BinaryAffine.summary q.1 (Guarded.alphabet q)) r = true ↔
      ∀ a,q.1.eval a = true → r.eval a = true := by
  have scope : ∀ l ∈ r.map Unate.flip, Unate.flip l ∈ Guarded.alphabet q := by
    intro l hl
    obtain ⟨⟨v,b⟩,seen,rfl⟩ := List.mem_map.mp hl
    rw [BinaryAffine.flip_involutive]
    apply ConsequenceClosure.signedNames_mem.mpr
    exact CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ (List.mem_append_left _ listed),b,seen⟩)
  rw [excludes,BinaryAffine.summary_blocks_iff thin scope]
  constructor
  · intro no a valid
    cases ev : r.eval a
    · exact (no ⟨a,valid,(BinaryAffine.pins_miss r a).mpr ev⟩).elim
    · rfl
  · rintro implied ⟨a,valid,miss⟩
    exact Bool.false_ne_true (((BinaryAffine.pins_miss r a).mp miss).symm.trans (implied a valid))

theorem prune_preserves {q : Query} (thin : Context.Binary q.1) (a : Nat → Bool) :
    Guarded.Holds (pruneImplied q) a ↔ Guarded.Holds q a := by
  constructor
  · rintro ⟨base,kept,phases⟩
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_,phases⟩
    intro r hr
    by_cases hit : excludes (BinaryAffine.summary q.1 (Guarded.alphabet q)) r = true
    · exact (excluded_exact thin hr).mp hit a base
    · exact (CNF.eval_eq_true_iff ..).mp kept r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩)
  · rintro ⟨base,guards,phases⟩
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_,phases⟩
    exact fun r hr => (CNF.eval_eq_true_iff ..).mp guards r (List.mem_filter.mp hr).1

theorem prune_all_entailed {q : Query} (thin : Context.Binary q.1)
    (entailed : ∀ r ∈ q.2.1,∀ a,q.1.eval a = true → r.eval a = true) :
    (pruneImplied q).2.1 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  simp [(excluded_exact thin hr).mpr (entailed r hr)]

def synthPruned (k : Nat) (q : Query) : Option (CNF Nat) :=
  if Context.widthCheck q.1 then synth k (pruneImplied q) else none

theorem synthPruned_exact {k : Nat} {q : Query} {g : CNF Nat} (hit : synthPruned k q = some g) :
    Context.Binary g ∧ ∀ a,g.eval a = true ↔ Guarded.Holds q a := by
  unfold synthPruned at hit
  split at hit
  · rename_i thin
    obtain ⟨width,correct⟩ := synth_exact hit
    exact ⟨width,fun a => (correct a).trans (prune_preserves ((Context.widthCheck_exact _).mp thin) a)⟩
  · contradiction

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev G := Guarded.encQuery
private abbrev Q := FourCube.encQuad

theorem pruneImplied_poly : ComputableInPolyTime pruneImplied G G := by
  let I := encPair G C
  let q := fst G C
  let table := snd G C
  let scan := fst I R
  let row := snd I R
  have saved := BinaryAffine.summary_poly.comp ((fst C (encPair C Q)).prod Guarded.alphabet_poly)
  have flipped := (map ComponentFrames.flip_poly).comp row
  have test : ComputableInPolyTime (fun x : (Query × CNF Nat) × Clause Nat => !excludes x.1.2 x.2)
      (encPair I R) encBool :=
    bool_not.comp (BinaryAffine.blocked_poly.comp ((table.comp scan).prod flipped))
  have kept := filterWithInput (test := fun (p : Query × CNF Nat) r => !excludes p.2 r)
    q.snd'.fst' test
  exact (q.fst'.prod (kept.prod q.snd'.snd')).comp (id'.prod saved)

theorem synthPruned_poly (k : Nat) : ComputableInPolyTime (synthPruned k) G (encOption C) :=
  ((computableInPolyTime_all_length_le 2).comp (fst C (encPair C Q))).ite
    ((synth_poly k).comp pruneImplied_poly) (const none)

namespace DepthExamples

theorem prune_family_empty (m : Nat) : (pruneImplied (query m)).2.1 = [] :=
  prune_all_entailed (family_width m).1 (fun _ hr a ha => binary_entails_each hr a ha)

theorem pruned_family_succeeds (m : Nat) : ∃ g,synthPruned 0 (query m) = some g := by
  let u := pruneImplied (query m)
  have thin : Context.Binary u.1 := (family_width m).1
  have empty : u.2.1 = [] := prune_family_empty m
  have wide : ∀ r ∈ u.2.1,r.length ≤ 3 := by simp [empty]
  have count : u.2.1.numVars = 0 := by rw [empty]; rfl
  have ready := ready_at_guard_count thin wide
  rw [count] at ready
  have holds (a : Nat → Bool) := (prune_preserves (family_width m).1 a).trans (already_binary m a)
  have closed : BoundaryStates.MajorityClosed (Guarded.Holds u) := by
    intro a b c va vb vc
    exact (holds _).mpr (BinaryCoreSummary.widthTwo_majority _ thin _ _ _
      ((holds a).mp va) ((holds b).mp vb) ((holds c).mp vc))
  obtain ⟨g,result⟩ := synth_of_majority ready closed
  exact ⟨g,by simpa [synthPruned,(Context.widthCheck_exact _).mpr (family_width m).1] using result⟩

end DepthExamples
end CanonicalResidual.FourCube.RecursiveSeparator
