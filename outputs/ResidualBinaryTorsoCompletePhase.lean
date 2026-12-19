import ResidualBinaryTorsoMinimumUnits
import ResidualBinaryTorsoImpliedRows

/-! Reduce an entire two-pivot phase, retaining both positive and negative answers
when implication removes every still-wide row. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CompletePhase

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open PropagationRepair (opposite)

set_option maxHeartbeats 1750000

private theorem eval_split (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ (binaryPart f).eval a = true ∧ (widePart f).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro all
    exact ⟨fun r used => all r (List.mem_filter.mp used).1,fun r used => all r (List.mem_filter.mp used).1⟩
  · rintro ⟨bin,wide⟩ r used
    by_cases short : r.length ≤ 2
    · exact bin r (List.mem_filter.mpr ⟨used,decide_eq_true short⟩)
    · exact wide r (List.mem_filter.mpr ⟨used,by simp [short]⟩)

private theorem eval_cofactor (f : CNF Nat) (s : SeedPair) (a : Nat → Bool) (fixed : Holds (pins s) a) :
    (cofactor (f,s)).eval a = f.eval a := by
  have left : a s.1.1 = !s.1.2 := fixed (opposite s.1) (by simp [pins])
  have right : a s.2.1 = !s.2.2 := fixed (opposite s.2) (by simp [pins])
  rw [cofactor,CNF.eval_restrict_of_eq right,CNF.eval_restrict_of_eq left]

def stripAll (p : CNF Nat × Clause Nat) : CNF Nat := p.1.map fun r => BinaryConflict.strip (p.2,r)

private theorem strip_all_exact (f : CNF Nat) {k : Clause Nat} {a : Nat → Bool} (known : Holds k a) :
    (stripAll (f,k)).eval a = true ↔ f.eval a = true := by
  simp only [stripAll,CNF.eval_eq_true_iff,List.forall_mem_map]
  apply forall_congr' fun r => forall_congr' fun _ => ?_
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,used,yes⟩
    exact ⟨l,(List.mem_filter.mp used).1,yes⟩
  · rintro ⟨l,used,yes⟩
    refine ⟨l,List.mem_filter.mpr ⟨used,?_⟩,yes⟩
    have absent : k.contains (opposite l) = false := by
      apply Bool.eq_false_iff.mpr
      intro contrary
      have oppositeTrue := known _ (List.contains_iff_mem.mp contrary)
      change a l.1 = !l.2 at oppositeTrue
      rw [yes] at oppositeTrue
      cases h : l.2 <;> simp [h] at oppositeTrue
    change (!k.contains (opposite l)) = true
    rw [absent]
    rfl

def facts (f : CNF Nat) (s : SeedPair) : Clause Nat := collect (cofactor (f,s),vocabulary f)

def fragments (f : CNF Nat) (s : SeedPair) : CNF Nat :=
  stripAll (cofactor (widePart f,s),facts f s)

abbrev Plan := GuardImplicationTable.Oracle × CNF Nat × SeedPair × Clause Nat

def compileWith (p : Plan) : CNF Nat :=
  let retained := MinimumUnits.basis (p.1,pins p.2.2.1 ++ p.2.2.2)
  let rest := stripAll (cofactor (p.2.1,p.2.2.1),p.2.2.2)
  units retained ++ ImpliedRows.trim ((p.1,retained),rest)

def compiled (f : CNF Nat) (s : SeedPair) : CNF Nat :=
  compileWith (GuardImplicationTable.build (binaryPart f),widePart f,s,facts f s)

theorem compiled_exact (f : CNF Nat) (s : SeedPair) (a : Nat → Bool) :
    (binaryPart f ++ compiled f s).eval a = (f ++ units (pins s)).eval a := by
  let bin := binaryPart f
  let oracle := GuardImplicationTable.build bin
  let k := facts f s
  let retained := MinimumUnits.basis (oracle,pins s ++ k)
  let g := fragments f s
  let rest := ImpliedRows.trim ((oracle,retained),g)
  have trim {base : bin.eval a = true} {known : Holds retained a} :
      rest.eval a = g.eval a := ImpliedRows.trim_exact (binary_width f) _ _ base known
  have pinsExact : Holds (pins s ++ k) a ↔ Holds (pins s) a ∧ Holds k a := by
    constructor
    · intro both
      exact ⟨fun l h => both l (List.mem_append_left _ h),fun l h => both l (List.mem_append_right _ h)⟩
    · rintro ⟨first,second⟩ l seen
      exact (List.mem_append.mp seen).elim (first l) (second l)
  have reconstruct (base : bin.eval a = true) : Holds retained a ↔ Holds (pins s ++ k) a :=
    MinimumUnits.basis_exact (binary_width f) _ base
  apply Bool.eq_iff_iff.mpr
  change (bin ++ (units retained ++ rest)).eval a = true ↔ (f ++ units (pins s)).eval a = true
  simp only [CNF.eval_append,Bool.and_eq_true,units_exact]
  constructor
  · rintro ⟨base,short,other⟩
    obtain ⟨pinned,known⟩ := pinsExact.mp ((reconstruct base).mp short)
    have full : g.eval a = true := (trim (base := base) (known := short)).symm.trans other
    have wide := (strip_all_exact (cofactor (widePart f,s)) known).mp full
    rw [eval_cofactor _ _ _ pinned] at wide
    exact ⟨(eval_split f a).mpr ⟨base,wide⟩,pinned⟩
  · rintro ⟨model,pinned⟩
    obtain ⟨base,wide⟩ := (eval_split f a).mp model
    have residual : (cofactor (f,s)).eval a = true := (eval_cofactor f s a pinned).trans model
    have known : Holds k a := collect_sound (p := (cofactor (f,s),vocabulary f)) residual
    have short := (reconstruct base).mpr (pinsExact.mpr ⟨pinned,known⟩)
    have widePhase := (eval_cofactor (widePart f) s a pinned).trans wide
    have full : g.eval a = true := (strip_all_exact _ known).mpr widePhase
    exact ⟨base,short,(trim (base := base) (known := short)).trans full⟩

theorem compiled_sat (f : CNF Nat) (s : SeedPair) :
    (binaryPart f ++ compiled f s).Satisfiable ↔ UnitConsequences.Feasible f (pins s) := by
  change (∃ a : Nat → Bool,(binaryPart f ++ compiled f s).eval a = true) ↔ _
  unfold UnitConsequences.Feasible
  apply exists_congr fun a => ?_
  rw [compiled_exact,CNF.eval_append,Bool.and_eq_true,units_exact]

def checkWith (p : Overlay.Cache × CNF Nat) : Option Bool :=
  if p.2.all (fun r => decide (r.length ≤ 2)) then some (Overlay.solve p) else none

def solve (p : CNF Nat × SeedPair) : Option Bool :=
  let cache := Overlay.cache (binaryPart p.1)
  checkWith (cache,compileWith (cache.1,widePart p.1,p.2,facts p.1 p.2))

private theorem solve_eq (f : CNF Nat) (s : SeedPair) :
    solve (f,s) = checkWith (Overlay.cache (binaryPart f),compiled f s) := rfl

theorem solve_exact {f : CNF Nat} {s : SeedPair} {answer : Bool} (out : solve (f,s) = some answer) :
    answer = true ↔ UnitConsequences.Feasible f (pins s) := by
  by_cases narrow : ∀ r ∈ compiled f s,r.length ≤ 2
  · have pass : (compiled f s).all (fun r => decide (r.length ≤ 2)) = true :=
      List.all_eq_true.mpr fun r used => decide_eq_true (narrow r used)
    have equals : Overlay.solve (Overlay.cache (binaryPart f),compiled f s) = answer := by
      simpa only [solve_eq,checkWith,ite_eq_left pass,Option.some.injEq] using out
    rw [← equals,Overlay.solve_exact (binary_width f) narrow,compiled_sat]
  · have fail : (compiled f s).all (fun r => decide (r.length ≤ 2)) ≠ true :=
      fun yes => narrow (fun r used => of_decide_eq_true (List.all_eq_true.mp yes r used))
    simp only [solve_eq,checkWith,ite_eq_right fail,reduceCtorEq] at out

theorem solve_finds_answer {f : CNF Nat} {s : SeedPair} (narrow : ∀ r ∈ compiled f s,r.length ≤ 2) :
    ∃ answer : Bool,solve (f,s) = some answer := by
  have pass : (compiled f s).all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun r used => decide_eq_true (narrow r used)
  exact ⟨Overlay.solve (Overlay.cache (binaryPart f),compiled f s),by rw [solve_eq,checkWith,ite_eq_left pass]⟩

theorem solve_none_iff (f : CNF Nat) (s : SeedPair) :
    solve (f,s) = none ↔ ∃ r ∈ compiled f s,2 < r.length := by
  classical
  by_cases narrow : ∀ r ∈ compiled f s,r.length ≤ 2
  · obtain ⟨answer,hit⟩ := solve_finds_answer narrow
    rw [hit]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨r,used,wide⟩
      exact (Nat.not_lt_of_ge (narrow r used) wide).elim
  · have fail : (compiled f s).all (fun r => decide (r.length ≤ 2)) ≠ true :=
      fun yes => narrow (fun r used => of_decide_eq_true (List.all_eq_true.mp yes r used))
    rw [solve_eq,checkWith,ite_eq_right fail]
    push Not at narrow
    exact ⟨fun _ => narrow,fun _ => rfl⟩

theorem positive_has_model {f : CNF Nat} {s : SeedPair} (out : solve (f,s) = some true) : f.Satisfiable := by
  obtain ⟨a,model,_⟩ := (solve_exact out).mp rfl
  exact ⟨a,model⟩

section Native

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev S := encPair L L
private abbrev Q := GuardImplicationTable.encOracle
private abbrev K := encPair Q (encList N)
private abbrev T := encPair C (encPair S R)
private abbrev P := encPair Q T
private abbrev J := encPair (encPair Q R) C

theorem strip_all_poly : ComputableInPolyTime stripAll (encPair C R) C :=
  mapWithInput (f := fun (p : CNF Nat × Clause Nat) r => BinaryConflict.strip (p.2,r)) (fst C R)
    (BinaryConflict.strip_poly.comp ((fst (encPair C R) R).snd'.prod (snd (encPair C R) R)))

attribute [local irreducible] collect cofactor ComputableInPolyTime encList encPair in
theorem facts_poly : ComputableInPolyTime (fun p : CNF Nat × SeedPair => facts p.1 p.2) (encPair C S) R :=
  collect_poly.comp (cofactor_poly.prod (board_poly.fst'.snd'.comp (fst C S)))

attribute [local irreducible] facts stripAll cofactor widePart ComputableInPolyTime encList encPair in
theorem fragments_poly :
    ComputableInPolyTime (fun p : CNF Nat × SeedPair => fragments p.1 p.2) (encPair C S) C :=
  strip_all_poly.comp ((cofactor_poly.comp ((wide_part_poly.comp (fst C S)).prod (snd C S))).prod facts_poly)

private theorem pins_poly : ComputableInPolyTime pins S R := by
  have flip : ComputableInPolyTime (opposite (V := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact cons' (flip.comp (fst L L)) (cons' (flip.comp (snd L L)) (const []))

attribute [local irreducible] stripAll MinimumUnits.basis ImpliedRows.trim ComputableInPolyTime encList encPair in
theorem compile_with_poly : ComputableInPolyTime compileWith P C := by
  let oracle := fst Q T
  let source := snd Q T
  have pinsAndFacts := listAppend' (pins_poly.comp source.snd'.fst') source.snd'.snd'
  have retained := MinimumUnits.basis_poly.comp (oracle.prod pinsAndFacts)
  have restricted := cofactor_poly.comp (source.fst'.prod source.snd'.fst')
  have rest := strip_all_poly.comp (restricted.prod source.snd'.snd')
  have stage : ComputableInPolyTime
      (fun p : Plan => ((p.1,MinimumUnits.basis (p.1,pins p.2.2.1 ++ p.2.2.2)),
        stripAll (cofactor (p.2.1,p.2.2.1),p.2.2.2))) P J := (oracle.prod retained).prod rest
  have unit : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  have units := (map unit).comp (fst (encPair Q R) C).snd'
  exact (listAppend' units ImpliedRows.trim_poly).comp stage

attribute [local irreducible] Overlay.solve ComputableInPolyTime encList encPair in
theorem check_with_poly : ComputableInPolyTime checkWith (encPair K C) (encOption B) := by
  let job := encPair K C
  have narrow := allWithInput (test := fun (_ : Overlay.Cache × CNF Nat) r => decide (r.length ≤ 2))
    (snd K C) (unary_le' ((length_list L).comp (snd job R)) (const 2))
  exact narrow.ite ((optionSome B).comp Overlay.solve_poly) (const none)

attribute [local irreducible] compileWith checkWith facts ImpliedRows.trim Overlay.cache ComputableInPolyTime encList encPair in
theorem solve_poly : ComputableInPolyTime solve (encPair C S) (encOption B) := by
  let cached := Overlay.cache_poly.comp (binary_part_poly.comp (fst C S))
  let inputs := (wide_part_poly.comp (fst C S)).prod ((snd C S).prod facts_poly)
  have stage := cached.prod inputs
  let oracle := (fst K T).fst'
  have formula := compile_with_poly.comp (oracle.prod (snd K T))
  exact (check_with_poly.comp (((fst K T).prod formula).comp stage)).of_enc_eq (fun _ => rfl)

end Native

private def test (entailed : Bool) : CNF Nat :=
  [[(2,false),(3,true)],[(3,false),(4,true)],[(0,true),(1,true),(8,true)],
    [(2,false),(4,entailed),(6,true)]]

private def seed : SeedPair := ((0,true),(1,true))

-- Replay both controls with the same binary base and row supports, flipping one sign.
#eval [true,false].map fun sign =>
  let f := test sign
  let cache := Overlay.cache (binaryPart f)
  ((fragments f seed).map List.length,Overlay.boundary (cache,compiled f seed),solve (f,seed))

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CompletePhase
