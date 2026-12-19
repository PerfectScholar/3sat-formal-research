import ResidualCNFPinHallNative

/-! One incidence projection serves a batch of sign assignments on a common scope. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundaryStates (Fits)

abbrev Batch := Problem × List (Clause Nat)
abbrev Ready := List Nat × CNF Nat

def within (p : List Nat × Clause Nat) : Bool := p.2.all fun l => p.1.contains l.1

theorem within_iff {names : List Nat} {pins : Clause Nat} :
    within (names,pins) = true ↔ ∀ l ∈ pins, l.1 ∈ names := by
  simp only [within,List.all_eq_true,List.contains_iff_mem]

theorem prepared_exact (p : Problem) (pins : Clause Nat) (covered : within (p.2,pins) = true) :
    (trim p ++ pinRows pins : CNF Nat).Satisfiable ↔ ∃ a, p.1.eval a = true ∧ Fits a pins := by
  constructor
  · rintro ⟨a,h⟩
    rw [CNF.eval_append,Bool.and_eq_true] at h
    obtain ⟨b,agrees,original⟩ := (trim_projection p a).mp h.1
    have reads := (pinRows_exact pins a).mp h.2
    exact ⟨b,original,fun l hl => (agrees _ (List.mem_append_left _ (within_iff.mp covered l hl))).trans
      (reads l hl)⟩
  · rintro ⟨a,h,fit⟩
    have keep := (trim_projection p a).mpr ⟨a,fun _ _ => rfl,h⟩
    refine ⟨a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨keep,(pinRows_exact pins a).mpr fit⟩

def solveOn (p : Ready × Clause Nat) : Option Bool :=
  if within (p.1.1,p.2) then decideSmall (p.1.2 ++ pinRows p.2) else none

def prepare (b : Batch) : Ready × List (Clause Nat) := ((b.1.2,trim b.1),b.2)

def scan (b : Ready × List (Clause Nat)) : List (Option Bool) := b.2.map fun pins => solveOn (b.1,pins)

def batch (b : Batch) : List (Option Bool) := scan (prepare b)

theorem batch_length (b : Batch) : (batch b).length = b.2.length := by
  simp [batch,scan,prepare]

theorem batch_reply {b : Batch} {n : Nat} {ans : Bool} (hit : (batch b)[n]? = some (some ans)) :
    ∃ pins, b.2[n]? = some pins ∧ within (b.1.2,pins) = true ∧
      (ans = true ↔ ∃ a, b.1.1.eval a = true ∧ Fits a pins) := by
  change (b.2.map fun pins => solveOn ((b.1.2,trim b.1),pins))[n]? = some (some ans) at hit
  rw [List.getElem?_map] at hit
  cases orig : b.2[n]? with
  | none => simp [orig] at hit
  | some pins =>
    have marker : solveOn ((b.1.2,trim b.1),pins) = some ans := by
      simpa only [orig,Option.map_some,Option.some.injEq] using hit
    by_cases scope : within (b.1.2,pins) = true
    · have decision : decideSmall (trim b.1 ++ pinRows pins) = some ans := by
        simpa only [solveOn,ite_eq_left scope] using marker
      exact ⟨pins,rfl,scope,(decideSmall_exact decision).trans (prepared_exact b.1 pins scope)⟩
    · simp only [solveOn,ite_eq_right scope,reduceCtorEq] at marker

private abbrev B := encBool
private abbrev C := encCNF
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Names := encList N
private abbrev S := encPair Names C
private abbrev A := encPair C Names
private abbrev O := encOption B
private abbrev Outputs := encList O

private theorem within_poly : ComputableInPolyTime within (encPair Names R) B := by
  let T := encPair Names R
  unfold within
  exact allWithInput (test := fun (p : List Nat × Clause Nat) l => p.1.contains l.1)
    (snd Names R) (contains (fst T L).fst' (snd T L).fst')

private theorem pinRows_poly : ComputableInPolyTime pinRows R C := map (cons' id' (const []))

theorem solveOn_poly : ComputableInPolyTime solveOn (encPair S R) O := by
  let pins := snd S R
  let keep := fst S R
  let allowed := within_poly.comp (keep.fst'.prod pins)
  let mixed := listAppend' keep.snd' (pinRows_poly.comp pins)
  exact allowed.ite (decideSmall_poly.comp mixed) (const none)

theorem prepare_poly : ComputableInPolyTime prepare (encPair A C) (encPair S C) := by
  let root := fst A C
  exact (root.snd'.prod (trim_poly.comp root)).prod (snd A C)

theorem batch_poly : ComputableInPolyTime batch (encPair A C) Outputs := by
  let W := encPair S C
  have each := solveOn_poly.comp ((fst W R).fst'.prod (snd W R))
  have scanMachine := mapWithInput (f := fun (p : Ready × List (Clause Nat)) r => solveOn (p.1,r)) (snd S C) each
  exact scanMachine.comp prepare_poly

end CanonicalResidual.CNFPinHall
