import ResidualConditionalHornGroupedClosureNative
import ResidualAffineFrameConsequences
import ResidualAffineCertificateNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure
  (finish)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 19500
set_option maxHeartbeats 4100000

abbrev Mixed := XORSAT.System × Rows
abbrev Input := XORSAT.System × Rows × List Group

def joint (s : Mixed) : XORSAT.System := s.1 ++ AffineFrameConsequences.hull s.2

theorem joint_holds {s : Mixed} {a : Nat → Bool}
    (shape : ∀ r ∈ s.2,r.length ≤ 2) (aff : s.1.Holds a) (model : s.2.eval a = true) :
    (joint s).Holds a :=
  (holds_append ..).mpr ⟨aff,AffineFrameConsequences.hull_holds shape model⟩

def checks (s : Mixed) (g : Group) : Bool :=
  !XORSAT.solve (joint (s.1,g.2 ++ s.2))

theorem check_sound {f base : Rows} {es : XORSAT.System} {h : Row} {a : Nat → Bool}
    (shape : ∀ r ∈ base,r.length ≤ 2) (aff : es.Holds a)
    (model : f.eval a = true) (known : base.eval a = true)
    (rejected : checks (es,base) (group f (layouts f) h) = true) :
    h.eval a = true := by
  cases value : h.eval a
  · have pinsModel := false_head_forces_pins model value
    have gModel := cofactor_sound model pinsModel
    have bodyWidth : ∀ r ∈ (group f (layouts f) h).2 ++ base,r.length ≤ 2 := by
      intro r used
      exact (List.mem_append.mp used).elim (cofactor_width f _ r) (shape r)
    have context : ((group f (layouts f) h).2 ++ base).eval a = true := by
      rw [CNF.eval_append,Bool.and_eq_true]
      exact ⟨gModel,known⟩
    have lives : XORSAT.solve (joint (es,(group f (layouts f) h).2 ++ base)) = true :=
      (XORSAT.solve_eq_true_iff _).mpr ⟨a,joint_holds (s := (es,_)) bodyWidth aff context⟩
    simp [checks,lives] at rejected
  · rfl

def learn (p : Input) : Rows :=
  (p.2.2.filter (checks (p.1,p.2.1))).map Prod.fst

def assemble (f : Rows) : Input :=
  let p := Grouped.prepare f
  (AffineCertificate.extract f,Grouped.close p,p.2.1)

def updated (p : Input) : Rows := p.2.1 ++ learn p

theorem learned_heads {p : Input} {r : Row} (used : r ∈ learn p) :
    ∃ g ∈ p.2.2,g.1 = r ∧ checks (p.1,p.2.1) g = true := by
  obtain ⟨g,listed,found⟩ := List.mem_map.mp used
  exact ⟨g,(List.mem_filter.mp listed).1,found,(List.mem_filter.mp listed).2⟩

theorem inserts {f : Rows} {h : Row} (target : h ∈ heads (layouts f))
    (yes : checks ((assemble f).1,(assemble f).2.1) (group f (layouts f) h) = true) :
    h ∈ learn (assemble f) := by
  refine List.mem_map.mpr ⟨group f (layouts f) h,?_ ,rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_map_of_mem target,yes⟩

theorem learned_width (f : Rows) : ∀ r ∈ updated (assemble f),r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with base | new
  · exact Grouped.after_width f _ r base
  · obtain ⟨g,listed,rfl,_⟩ := learned_heads new
    obtain ⟨h,seen,rfl⟩ := List.mem_map.mp listed
    exact head_width seen

theorem learned_sound {f : Rows} {a : Nat → Bool} (model : f.eval a = true) :
    (updated (assemble f)).eval a = true := by
  have base := Grouped.after_sound model (Grouped.prepare f).2.2.length
  rw [updated,CNF.eval_append,Bool.and_eq_true]
  refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨g,listed,rfl,proved⟩ := learned_heads used
  obtain ⟨h,_seen,rfl⟩ := List.mem_map.mp listed
  exact check_sound (Grouped.after_width f _) (AffineCertificate.extract_holds model) model base proved

def report (f : Rows) (p : Input) : Option Bool :=
  if XORSAT.solve (joint (p.1,p.2.1)) then finish f (updated p) else some false

def attempt (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then report f (assemble f) else none

theorem attempt_exact {f : Rows} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold attempt at hit
  split at hit
  next wide =>
    have shape : WidthThree f := fun r used => of_decide_eq_true (List.all_eq_true.mp wide r used)
    change b = true ↔ WidthThree f ∧ f.Satisfiable
    rw [and_iff_right shape]
    unfold report at hit
    split at hit
    · unfold finish at hit
      split at hit
      · exact (TwoTerminal.finishBinary_sound hit).trans (exists_congr (fun _ => FusionClosure.reduced_exact learned_sound))
      next bad =>
        obtain rfl := (Option.some.inj hit).symm
        refine iff_of_false Bool.false_ne_true ?_
        rintro ⟨a,model⟩
        exact bad ((TwoSAT.solve_eq_true_iff _).mpr ⟨learned_width f,⟨a,learned_sound model⟩⟩)
    next impossible =>
      obtain rfl := (Option.some.inj hit).symm
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,model⟩
      have facts := Grouped.after_sound model (Grouped.prepare f).2.2.length
      exact impossible ((XORSAT.solve_eq_true_iff _).mpr
        ⟨a,joint_holds (Grouped.after_width f _) (AffineCertificate.extract_holds model) facts⟩)
  · contradiction

def solve (f : Rows) : Option Bool := (attempt f).orElse (fun _ => Grouped.solve f)

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases verdict : attempt f with
  | none => exact Grouped.solve_exact (by simpa [solve,verdict] using hit)
  | some c => exact attempt_exact (verdict.trans (by simpa [solve,verdict] using hit))

#print axioms joint_holds
#print axioms check_sound
#print axioms inserts
#print axioms learned_width
#print axioms learned_sound
#print axioms attempt_exact
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck
