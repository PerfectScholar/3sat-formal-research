import ResidualAffineFrameCompactHullNative
import ResidualConditionalHornGroupedAffineCheckNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Compact

open Cslib.Logic.PL Cslib.Complexity
open AffineRelativeBasis (holds_append)
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 3700000

def joint (s : Mixed) : XORSAT.System := s.1 ++ AffineFrameConsequences.Compact.build s.2

theorem joint_exact (s : Mixed) (thin : ∀ r ∈ s.2,r.length ≤ 2) (a : Nat → Bool) :
    (joint s).Holds a ↔ (AffineCheck.joint s).Holds a := by
  simp only [joint,AffineCheck.joint,holds_append,AffineFrameConsequences.Compact.build_exact thin]

theorem solve_joint_eq (s : Mixed) (thin : ∀ r ∈ s.2,r.length ≤ 2) :
    XORSAT.solve (joint s) = XORSAT.solve (AffineCheck.joint s) := by
  apply Bool.eq_iff_iff.mpr
  rw [XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff]
  exact exists_congr (joint_exact s thin)

def checks (s : Mixed) (g : Group) : Bool :=
  !XORSAT.solve (joint (s.1,g.2 ++ s.2))

def learn (p : Input) : Rows :=
  (p.2.2.filter (checks (p.1,p.2.1))).map Prod.fst

def updated (p : Input) : Rows := p.2.1 ++ learn p

theorem checks_eq (s : Mixed) (g : Group)
    (gWidth : ∀ r ∈ g.2,r.length ≤ 2) (sWidth : ∀ r ∈ s.2,r.length ≤ 2) :
    checks s g = AffineCheck.checks s g := by
  unfold checks AffineCheck.checks
  rw [solve_joint_eq]
  exact fun r row => (List.mem_append.mp row).elim (gWidth r) (sWidth r)

theorem learn_eq (f : Rows) : learn (assemble f) = AffineCheck.learn (assemble f) := by
  have basisWidth : ∀ r ∈ (assemble f).2.1,r.length ≤ 2 :=
    Grouped.after_width f (Grouped.prepare f).2.2.length
  unfold learn AffineCheck.learn
  congr 1
  apply List.filter_congr
  intro g used
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp used
  exact checks_eq _ _ (cofactor_width f _) basisWidth

def report (f : Rows) (p : Input) : Option Bool :=
  if XORSAT.solve (joint (p.1,p.2.1)) then finish f (updated p) else some false

theorem report_eq (f : Rows) : report f (assemble f) = AffineCheck.report f (assemble f) := by
  unfold report AffineCheck.report updated AffineCheck.updated
  rw [solve_joint_eq,learn_eq]
  exact Grouped.after_width f (Grouped.prepare f).2.2.length

def attempt (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then report f (assemble f) else none

theorem attempt_eq (f : Rows) : attempt f = AffineCheck.attempt f := by
  simp only [attempt,AffineCheck.attempt,report_eq]

def solve (f : Rows) : Option Bool := (attempt f).orElse (fun _ => Grouped.solve f)

theorem solve_eq (f : Rows) : solve f = AffineCheck.solve f := by
  simp only [solve,AffineCheck.solve,attempt_eq]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  AffineCheck.solve_exact (by rwa [solve_eq] at hit)

open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev E := XORSAT.encoding
private abbrev G := encPair R C
private abbrev Gs := encList G
private abbrev M := encPair E C
private abbrev Q := encPair E (encPair C Gs)

private theorem joint_poly : ComputableInPolyTime joint M E :=
  listAppend' (fst E C) (AffineFrameConsequences.Compact.build_poly.comp (snd E C))

attribute [local irreducible] joint in
private theorem checks_poly : ComputableInPolyTime (fun p : Mixed × Group => checks p.1 p.2)
    (encPair M G) B := by
  let base := fst M G
  let ctx := listAppend' (snd M G).snd' base.snd'
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (joint_poly.comp (base.fst'.prod ctx)))

attribute [local irreducible] checks in
private theorem learn_poly : ComputableInPolyTime learn Q C := by
  let p := fst Q G
  let g := snd Q G
  let tested := checks_poly.comp ((p.fst'.prod p.snd'.fst').prod g)
  let selected := filterWithInput (test := fun (p : Input) g => checks (p.1,p.2.1) g)
    (snd E (encPair C Gs)).snd' tested
  exact (map (fst R C)).comp selected

attribute [local irreducible] learn in
private theorem updated_poly : ComputableInPolyTime updated Q C :=
  listAppend' (snd E (encPair C Gs)).fst' learn_poly

attribute [local irreducible] joint updated finish in
private theorem report_poly : ComputableInPolyTime (fun p : Rows × Input => report p.1 p.2)
    (encPair C Q) O := by
  let data := snd C Q
  let tests := XORSAT.computableInPolyTime_solve.comp (joint_poly.comp (data.fst'.prod data.snd'.fst'))
  let reply := finish_poly.comp ((fst C Q).prod (updated_poly.comp data))
  exact tests.ite reply (const (some false))

attribute [local irreducible] report assemble in
theorem attempt_poly : ComputableInPolyTime attempt C O :=
  (computableInPolyTime_all_length_le 3).ite (report_poly.comp (id'.prod assemble_poly)) (const none)

attribute [local irreducible] attempt Grouped.solve in
theorem solve_poly : ComputableInPolyTime solve C O := orElse_poly attempt_poly Grouped.solve_poly

#print axioms joint_exact
#print axioms solve_joint_eq
#print axioms attempt_eq
#print axioms solve_eq
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Compact
