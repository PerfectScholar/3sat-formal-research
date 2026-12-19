import SharedCofactorFold

/-! A checked polynomial-bit-time transition from a supplied shared-factor
proposal. This verifier is not a search procedure for finding proposals. -/
namespace CanonicalResidual.Coverage.SharedCofactorFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open ThreeGroupsOneException (Formula)

abbrev F := encCNF
abbrev Param := Nat × Parts
abbrev P := encPair encNat E
abbrev Request := Formula × Param
abbrev Q := encPair F P

private theorem guarded_poly (s : Bool) : ComputableInPolyTime
    (fun q : Nat × Formula => guarded q.1 s q.2) (encPair encNat F) F := by
  let A := encPair encNat F
  have clause := cons' (((fst A R).fst').prod (const s)) (snd A R)
  exact mapWithInput (f := fun (q : Nat × Formula) r => (q.1,s)::r) (snd encNat F) clause

theorem source_poly : ComputableInPolyTime (fun q : Param => source q.1 q.2) P F := by
  let pivot := fst encNat E
  let fields := snd encNat E
  let base := fields.fst'.fst'
  let shared := fields.fst'.snd'
  have tail (b : Bool) : ComputableInPolyTime
      (fun q : Param => if b then q.2.2.1 else q.2.2.2) P R := by
    cases b
    · exact fields.snd'.snd'
    · exact fields.snd'.fst'
  have side (b : Bool) : ComputableInPolyTime
      (fun q : Param => guarded q.1 b (q.2.1.2 ++ [if b then q.2.2.1 else q.2.2.2])) P F := by
    cases b
    · exact (guarded_poly false).comp (pivot.prod
        (listAppend' shared (cons' (tail false) (const (encOut := F) []))))
    · exact (guarded_poly true).comp (pivot.prod
        (listAppend' shared (cons' (tail true) (const (encOut := F) []))))
  exact listAppend' base (listAppend' (side true) (side false))

theorem namesBefore_poly : ComputableInPolyTime namesBefore E F := by
  let base := fst (encPair F F) (encPair R R)
  let tail := snd (encPair F F) (encPair R R)
  exact listAppend' (listAppend' base.fst' base.snd')
    (cons' tail.fst' (cons' tail.snd' (const (encOut := F) [])))

def passes (q : Request) : Bool :=
  (q.1 == source q.2.1 q.2.2) && !(namesBefore q.2.2).vars.contains q.2.1 &&
    PairLearning.widthCheck (folded q.2.2)

theorem passes_poly : ComputableInPolyTime passes Q encBool := by
  let request := snd F P
  let fields := request.snd'
  have actual := source_poly.comp request
  have same := beq (fst F P) actual
  have vars := SAT.computableInPolyTime_vars.comp (namesBefore_poly.comp fields)
  have clean := bool_not.comp (contains vars request.fst')
  have width := PairLearning.widthCheck_poly.comp (folded_poly.comp fields)
  exact bool_and' (bool_and' same clean) width

def checked (q : Request) : Option Formula :=
  if passes q then some (folded q.2.2) else none

theorem checked_poly : ComputableInPolyTime checked Q (encOption F) :=
  passes_poly.ite ((optionSome F).comp (folded_poly.comp (snd F P).snd')) (const none)

theorem passes_exact (q : Request) : passes q = true ↔
    q.1 = source q.2.1 q.2.2 ∧ Clean q.2.1 q.2.2 ∧
      ∀ r ∈ folded q.2.2, r.length ≤ 3 := by
  have absent : (namesBefore q.2.2).vars.contains q.2.1 ≠ true ↔ q.2.1 ∉ (namesBefore q.2.2).vars :=
    not_congr List.contains_iff_mem
  simp only [passes,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,
    absent,Clean,PairLearning.widthCheck_iff]
  tauto

theorem checked_joint {q : Request} {g : Formula} (hit : checked q = some g) :
    (∀ a, g.eval a = true ↔ ∃ w : Nat → Bool, (∀ v, v ≠ q.2.1 → w v = a v) ∧ q.1.eval w = true) ∧
    g.numVars < q.1.numVars ∧ (encCNF g).length ≤ (encCNF q.1).length ∧
    ∀ r ∈ g, r.length ≤ 3 := by
  by_cases guard : passes q = true
  · have eq : folded q.2.2 = g := by simpa [checked,guard] using hit
    obtain ⟨same,clean,width⟩ := (passes_exact q).mp guard
    rw [← eq,same]
    exact ⟨projection clean,strict_rank clean,stored_bits _ _,width⟩
  · simp [checked,guard] at hit

theorem checked_request_bits {q : Request} {g : Formula} (hit : checked q = some g) :
    (Q q).length ≤ 13*(F q.1).length+6 := by
  by_cases guard : passes q = true
  · have same := ((passes_exact q).mp guard).1
    have bound := proposal_bits q.2.1 q.2.2
    rw [← same] at bound
    change (P q.2).length ≤ 11*(F q.1).length+5 at bound
    rw [length_encPair]
    change 2*(F q.1).length+1+(P q.2).length ≤ _
    omega
  · simp [checked,guard] at hit

theorem worked_checked : checked (source 0 worked,(0,worked)) = some (folded worked) := by
  have gate : passes (source 0 worked,(0,worked)) = true := by decide +kernel
  simp [checked,gate]

end CanonicalResidual.Coverage.SharedCofactorFold

#print axioms CanonicalResidual.Coverage.SharedCofactorFold.checked_poly
#print axioms CanonicalResidual.Coverage.SharedCofactorFold.checked_joint
