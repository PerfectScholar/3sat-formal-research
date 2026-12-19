import ResidualSignedChoiceHallCoverageAnchorBinarySaturationNative
import ResidualBinaryFrameSharedProjectionNative

/-! Answer all seed conflicts certified by the common binary torso before probing any phase. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact clauseCheck_poly)

set_option maxHeartbeats 1500000

def binaryPart (f : CNF Nat) : CNF Nat := f.filter (fun r => decide (r.length ≤ 2))

theorem binary_width (f : CNF Nat) : ∀ r ∈ binaryPart f,r.length ≤ 2 :=
  fun _ used => of_decide_eq_true (List.mem_filter.mp used).2

private theorem restrict_subset {f g : CNF Nat} (sub : f ⊆ g) (u : Nat) (a : Bool) :
    f.restrict u a ⊆ g.restrict u a := by
  intro r used
  obtain ⟨old,prior,notYet,same⟩ := CNF.mem_restrict.mp used
  exact CNF.mem_restrict.mpr ⟨old,sub prior,notYet,same⟩

private theorem restrict_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (v : Nat) (b : Bool) :
    ∀ r ∈ f.restrict v b,r.length ≤ 2 := by
  intro r used
  obtain ⟨q,hq,_,eq⟩ := CNF.mem_restrict.mp used
  rw [← eq]
  exact (List.length_filter_le ..).trans (width q hq)

theorem binary_cofactor_width (f : CNF Nat) (s : SeedPair) :
    ∀ r ∈ cofactor (binaryPart f,s),r.length ≤ 2 :=
  restrict_width (restrict_width (binary_width f) _ _) _ _

theorem binary_cofactor_subset (f : CNF Nat) (s : SeedPair) :
    cofactor (binaryPart f,s) ⊆ cofactor (f,s) :=
  restrict_subset (restrict_subset (fun _ used => (List.mem_filter.mp used).1) _ _) _ _

private theorem binary_projection_keeps {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) :
    BinaryConflict.project (f,[]) = f := by
  have kept (r : Clause Nat) : BinaryConflict.strip ([],r) = r := by simp [BinaryConflict.strip]
  unfold BinaryConflict.project
  have same : f.map (fun r => BinaryConflict.strip ([],r)) = f := by simp [kept]
  change (f.map (fun r => BinaryConflict.strip ([],r))).filter (fun r => decide (r.length ≤ 2)) = f
  rw [same]
  exact List.filter_eq_self.mpr (fun _ used => decide_eq_true (width _ used))

theorem static_conflict_recognized {f : CNF Nat} {s : SeedPair}
    (dead : ¬ (cofactor (binaryPart f,s)).Satisfiable) :
    (BinaryConflict.report ((f,vocabulary f),s)).2.2 = true := by
  have no : BinaryConflict.rejects (cofactor (binaryPart f,s),[]) = true := by
    unfold BinaryConflict.rejects
    rw [binary_projection_keeps (binary_cofactor_width f s)]
    cases h : TwoSAT.solve (cofactor (binaryPart f,s))
    · rfl
    · exact (dead ((TwoSAT.solve_eq_true_iff _).mp h).2).elim
  have inherited := BinaryConflict.rejects_mono
    (big := collect (cofactor (f,s),vocabulary f)) (binary_cofactor_subset f s)
    (fun _ h => (List.not_mem_nil h).elim) no
  change (conflict _ || BinaryConflict.rejects _) = true
  rw [Bool.or_eq_true]
  exact .inr inherited

def static (o : GuardImplicationTable.Oracle) (s : SeedPair) : Bool :=
  (s.1.1 != s.2.1) && clauseCheck o (pairClause s)

theorem binary_pair_check {f : CNF Nat} {s : SeedPair} (different : s.1.1 ≠ s.2.1) :
    static (GuardImplicationTable.build (binaryPart f)) s = true ↔
      ¬ (cofactor (binaryPart f,s)).Satisfiable := by
  have valid : (s.1.1 != s.2.1) = true := by simpa using different
  unfold static
  rw [valid,Bool.true_and,clauseCheck_exact (binary_width f) (pairClause s) (show (pairClause s).length ≤ 2 from le_rfl)]
  constructor
  · rintro implied ⟨a,pinned⟩
    rw [cofactor,CNF.eval_restrict,CNF.eval_restrict] at pinned
    let b := Function.update (Function.update a s.2.1 (!s.2.2)) s.1.1 (!s.1.2)
    have onLeft : b s.1.1 = !s.1.2 := by simp [b]
    have onRight : b s.2.1 = !s.2.2 := by simp [b,Ne.symm different]
    obtain ⟨l,listed,good⟩ := (Clause.eval_eq_true_iff ..).mp (implied b pinned)
    simp only [pairClause,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · rw [good] at onLeft
      cases sign : s.1.2 <;> simp [sign] at onLeft
    · rw [good] at onRight
      cases sign : s.2.2 <;> simp [sign] at onRight
  · intro dead a model
    by_contra notPair
    have absent (l : Literal Nat) (used : l ∈ pairClause s) : a l.1 = !l.2 := by
      have unequal : a l.1 ≠ l.2 := fun yes => notPair ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,yes⟩)
      cases first : a l.1 <;> cases second : l.2 <;> simp_all
    have left := absent s.1 List.mem_cons_self
    have right := absent s.2 (List.mem_cons_of_mem _ List.mem_cons_self)
    exact dead ⟨a,by rw [cofactor,CNF.eval_restrict_of_eq right,CNF.eval_restrict_of_eq left]; exact model⟩

theorem static_sound {f : CNF Nat} {s : SeedPair} (value : static (GuardImplicationTable.build (binaryPart f)) s = true) :
    (BinaryConflict.report ((f,vocabulary f),s)).2.2 = true := by
  have distinct : s.1.1 ≠ s.2.1 := by
    have picked := (Bool.and_eq_true_iff.mp value).1
    simpa using picked
  exact static_conflict_recognized ((binary_pair_check distinct).mp value)

abbrev Prepared := GuardImplicationTable.Oracle × Frame

def prepare (f : CNF Nat) : Prepared :=
  (GuardImplicationTable.build (binaryPart f),(f,vocabulary f))

def fastFailure (p : Prepared × SeedPair) : Bool :=
  if static p.1.1 p.2 then true else (BinaryConflict.report (p.1.2,p.2)).2.2

theorem fast_failure_exact (f : CNF Nat) (s : SeedPair) :
    fastFailure (prepare f,s) = (BinaryConflict.report ((f,vocabulary f),s)).2.2 := by
  by_cases has : static (GuardImplicationTable.build (binaryPart f)) s = true
  · simpa [fastFailure,prepare,has] using (static_sound has).symm
  · simp [fastFailure,prepare,has]

def learned (f : CNF Nat) : CNF Nat :=
  let shared := prepare f
  ((seeds f).filter (fun s => fastFailure (shared,s))).map pairClause

theorem learned_exact (f : CNF Nat) : learned f = BinaryConflict.upgradedLearned f := by
  simp only [learned,BinaryConflict.upgradedLearned,BinaryConflict.upgradedReports,
    List.filter_map,List.map_map,Function.comp_def,fast_failure_exact]
  rfl

theorem closed_compatible {f : CNF Nat} (closed : BinaryConflict.upgradedLearned f = [])
    {s : SeedPair} (scheduled : s ∈ seeds f) (different : s.1.1 ≠ s.2.1) :
    ∃ a : Nat → Bool,(binaryPart f).eval a = true ∧
      a s.1.1 = !s.1.2 ∧ a s.2.1 = !s.2.2 := by
  classical
  have no : (BinaryConflict.report ((f,vocabulary f),s)).2.2 ≠ true := by
    intro failed
    have published := BinaryConflict.learned_has_certificate.mpr ⟨s,scheduled,failed,rfl⟩
    exact List.not_mem_nil (closed ▸ published)
  have can : (cofactor (binaryPart f,s)).Satisfiable := not_not.mp (fun dead =>
    no (static_conflict_recognized dead))
  obtain ⟨a,ha⟩ := can
  rw [cofactor,CNF.eval_restrict,CNF.eval_restrict] at ha
  let b := Function.update (Function.update a s.2.1 (!s.2.2)) s.1.1 (!s.1.2)
  exact ⟨b,ha,by simp [b],by simp [b,Ne.symm different]⟩

theorem actual_batch_fixed_compatible (f : CNF Nat) {s : SeedPair}
    (scheduled : s ∈ seeds (BatchSaturation.close f)) (different : s.1.1 ≠ s.2.1) :
    ∃ a : Nat → Bool,(binaryPart (BatchSaturation.close f)).eval a = true ∧
      a s.1.1 = !s.1.2 ∧ a s.2.1 = !s.2.2 :=
  closed_compatible (BatchSaturation.stabilize_closed _ BatchSaturation.projectedCorrect f) scheduled different

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encPair C R
private abbrev S := encPair L L
private abbrev Q := GuardImplicationTable.encOracle
private abbrev P := encPair Q F

theorem binary_part_poly : ComputableInPolyTime binaryPart C C :=
  filter (unary_le' (length_list L) (const 2))

theorem prepare_poly : ComputableInPolyTime prepare C P :=
  (GuardImplicationTable.build_poly.comp binary_part_poly).prod board_poly.fst'

private theorem encode_pair_clause_poly : ComputableInPolyTime pairClause S R :=
  cons' (fst L L) (cons' (snd L L) (const []))

private theorem static_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × SeedPair =>
    static p.1 p.2) (encPair Q S) B := by
  let s := snd Q S
  have apart := bool_not.comp (beq s.fst'.fst' s.snd'.fst')
  have check := clauseCheck_poly.comp ((fst Q S).prod (encode_pair_clause_poly.comp s))
  exact (bool_and' apart check).of_enc_eq (fun _ => rfl)

attribute [local irreducible] static BinaryConflict.report in
theorem fast_failure_poly : ComputableInPolyTime fastFailure (encPair P S) B := by
  have query := (fst P S).fst'.prod (snd P S)
  have fallback := BinaryConflict.report_poly.comp ((fst P S).snd'.prod (snd P S))
  exact (((static_poly.comp query).ite (const true) fallback.snd'.snd')).of_enc_eq (fun _ => rfl)

attribute [local irreducible] prepare fastFailure seeds pairClause in
theorem learned_poly : ComputableInPolyTime learned C C := by
  let frame := encPair C P
  have choose := filterWithInput (test := fun (p : CNF Nat × Prepared) s => fastFailure (p.2,s))
    (seeds_poly.comp (fst C P)) (fast_failure_poly.comp ((fst frame S).snd'.prod (snd frame S)))
  exact ((map encode_pair_clause_poly).comp (choose.comp (id'.prod prepare_poly))).of_enc_eq (fun _ => rfl)

private def pairControls : CNF Nat :=
  [[(0,false),(1,true)],[(2,false),(3,true)],
   [(0,false),(1,true),(4,true)],[(0,true),(1,true),(2,true)],[(2,false),(3,false),(0,true)]]

private def directlyForbidden : SeedPair := ((0,false),(1,true))

private def onlyAfterCofactor : SeedPair := ((0,true),(1,true))

theorem same_torso_different_seed :
    directlyForbidden ∈ seeds pairControls ∧ onlyAfterCofactor ∈ seeds pairControls ∧
    static (prepare pairControls).1 directlyForbidden = true ∧
    static (prepare pairControls).1 onlyAfterCofactor = false ∧
    fastFailure (prepare pairControls,directlyForbidden) = true ∧
    fastFailure (prepare pairControls,onlyAfterCofactor) = true := by decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso
