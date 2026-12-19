import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverNative
import ResidualProbeLinearSeedSchedule

/-! After applying the falsifying pins, share one binary implication
table across the remaining rows. One row whose every literal is
impossible suffices for a reverse certificate. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.One

open Cslib.Logic.PL Cslib.Complexity
open Shortening (Lit Binary)
open ProjectionWidth ProjectionWidth.RelativeBorder
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes)

set_option maxHeartbeats 1400000

def excluded (p : Oracle × Clause Nat) : Bool :=
  p.2.all fun l => precedes p.1 l l.negate

theorem excluded_iff {f : CNF Nat} (thin : Binary f) (d : Clause Nat) :
    excluded (build f,d) = true ↔ ¬ (f ++ [d]).Satisfiable := by
  constructor
  · intro all model
    obtain ⟨a,ha⟩ := model
    obtain ⟨base,dTrue⟩ : f.eval a = true ∧ d.eval a = true := by
      simpa [CNF.eval_append,CNF.eval_cons] using ha
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp dTrue
    have opposite := (BinaryClauseMinimum.table_exact thin l l.negate).mp (List.all_eq_true.mp all l used) a base on
    exact ((BinaryClauseMinimum.negated_value a l).mp opposite) on
  · intro unsat
    apply List.all_eq_true.mpr
    intro l used
    apply (BinaryClauseMinimum.table_exact thin l l.negate).mpr
    by_contra open_
    obtain ⟨a,base,fits⟩ := BinaryClauseMinimum.literal_live.mpr open_
    have dTrue := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,fits _ List.mem_cons_self⟩
    exact unsat ⟨a,by simp [CNF.eval_append,CNF.eval_cons,base,dTrue]⟩

def checkWith (p : CNF Nat × CNF Nat) : Bool :=
  if TwoSAT.solve p.2 then
    let o := build p.2
    p.1.any fun d => excluded (o,d)
  else true

def check (g : CNF Nat) : Bool := checkWith (g,HornHull.binaryPart g)

theorem check_iff (g : CNF Nat) : check g = true ↔
    ¬ (HornHull.binaryPart g).Satisfiable ∨
    ∃ d ∈ g, ¬ ((HornHull.binaryPart g) ++ [d]).Satisfiable := by
  let b := HornHull.binaryPart g
  have thin := Obstruction.binary_width g
  change checkWith (g,b) = true ↔ ¬ b.Satisfiable ∨ ∃ d ∈ g, ¬ (b ++ [d]).Satisfiable
  cases h : TwoSAT.solve b
  · have empty : ¬ b.Satisfiable := fun model => Bool.false_ne_true
      (h.symm.trans ((TwoSAT.solve_eq_true_iff _).mpr ⟨thin,model⟩))
    simp [checkWith,h,empty]
  · have model := ((TwoSAT.solve_eq_true_iff _).mp h).2
    have scan : checkWith (g,b) = g.any (fun d => excluded (build b,d)) := by simp [checkWith,h]
    rw [scan,List.any_eq_true]
    simp only [model,not_true_eq_false,false_or]
    constructor
    · rintro ⟨d,used,hit⟩
      exact ⟨d,used,(excluded_iff (f := b) thin d).mp hit⟩
    · rintro ⟨d,used,no⟩
      exact ⟨d,used,(excluded_iff (f := b) thin d).mpr no⟩

private theorem sat_of_subset {f g : CNF Nat} (sub : f ⊆ g) : g.Satisfiable → f.Satisfiable := by
  rintro ⟨a,model⟩
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (sub hr)⟩

theorem check_sound {g : CNF Nat} (yes : check g = true) : ¬ g.Satisfiable := by
  have sub : HornHull.binaryPart g ⊆ g := fun _ hr => (List.mem_filter.mp hr).1
  rcases (check_iff g).mp yes with no | ⟨d,used,no⟩
  · exact no ∘ sat_of_subset sub
  · have included : HornHull.binaryPart g ++ [d] ⊆ g := by
      intro r hr
      rcases List.mem_append.mp hr with old | extra
      · exact sub old
      · exact (List.mem_singleton.mp extra).symm ▸ used
    exact no ∘ sat_of_subset included

theorem check_mono {f g : CNF Nat} (sub : f ⊆ g) (yes : check f = true) : check g = true := by
  have bSub : HornHull.binaryPart f ⊆ HornHull.binaryPart g := fun _ hr =>
    List.mem_filter.mpr ⟨sub (List.mem_filter.mp hr).1,(List.mem_filter.mp hr).2⟩
  apply (check_iff g).mpr
  rcases (check_iff f).mp yes with no | ⟨d,used,no⟩
  · exact .inl (no ∘ sat_of_subset bSub)
  · refine .inr ⟨d,sub used,no ∘ sat_of_subset ?_⟩
    intro r hr
    exact (List.mem_append.mp hr).elim (fun hb => List.mem_append_left _ (bSub hb)) (List.mem_append_right _)

theorem check_complete_with_one {g : CNF Nat} (mostlyBinary : ∃ d : Clause Nat,g ⊆ HornHull.binaryPart g ++ [d] ∧ d ∈ g)
    (no : ¬ g.Satisfiable) : check g = true := by
  obtain ⟨d,sub,used⟩ := mostlyBinary
  exact (check_iff g).mpr (.inr ⟨d,used,no ∘ sat_of_subset sub⟩)

def consequences (p : Frame × Clause Nat) : CNF Nat := collect p.1.oracle p.1.pool p.2

def certifyWith (p : (Frame × Clause Nat) × CNF Nat) : Bool :=
  check ((p.1.1.binary ++ p.2).restrictList (pins p.1.2))

def certify (p : Frame × Clause Nat) : Bool := certifyWith (p,consequences p)

private theorem restrict_eval_of_agrees (f : CNF Nat) (ps : Clause Nat) (a : Nat → Bool)
    (agrees : ∀ l ∈ ps,a l.1 = l.2) : (f.restrictList ps).eval a = f.eval a := by
  induction ps generalizing f with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.restrictList_cons,ih _ (fun t ht => agrees t (List.mem_cons_of_mem _ ht)),
      CNF.eval_restrict_of_eq (agrees l List.mem_cons_self)]

theorem certifyWith_sound {p : Frame × Clause Nat} {h : CNF Nat}
    (yes : certifyWith (p,h) = true) {a : Nat → Bool}
    (model : (p.1.binary ++ h).eval a = true) : p.2.eval a = true := by
  by_contra miss
  have fits := (BinaryClauseMinimum.false_iff_fits a p.2).mp (Bool.eq_false_iff.mpr miss)
  exact check_sound yes ⟨a,(restrict_eval_of_agrees _ _ a fits).trans model⟩

theorem certificate_from_subset {p : Frame × Clause Nat} {s : CNF Nat}
    (sub : s ⊆ consequences p) (good : certifyWith (p,s) = true) : certify p = true :=
  check_mono (Probe.SupportClosure.LinearSeeds.restrictList_mono
    (fun _ hr => (List.mem_append.mp hr).elim (List.mem_append_left _) (fun hm => List.mem_append_right _ (sub hm))) _) good

theorem accepts_previous {p : Frame × Clause Nat} (good : BoundaryCover.certify p = true) : certify p = true := by
  have sub : useful p.1.oracle p.1.pool p.2 ⊆ consequences p := by
    intro d hd
    have h := List.mem_filter.mp hd
    exact List.mem_filter.mpr ⟨h.1,(Bool.and_eq_true_iff.mp h.2).1⟩
  apply certificate_from_subset sub
  apply (check_iff _).mpr
  left
  intro model
  have computed := (TwoSAT.solve_eq_true_iff _).mpr ⟨Obstruction.binary_width _,model⟩
  change (!TwoSAT.solve _) = true at good
  rw [computed] at good
  contradiction

def replace (p : Frame × Clause Nat) : CNF Nat :=
  if p.2.length ≤ 3 then [p.2] else
    let h := consequences p
    if certifyWith (p,h) then h else [p.2]

theorem replace_certified (p : Frame × Clause Nat) (long : 3 < p.2.length) (good : certify p = true) :
    replace p = consequences p := by
  unfold certify at good
  simp [replace,Nat.not_le_of_lt long,good]

theorem replace_width (f : CNF Nat) (r : Clause Nat) (good : certify (prepare f,r) = true) :
    ∀ d ∈ replace (prepare f,r),d.length ≤ 3 := by
  intro d seen
  by_cases small : r.length ≤ 3
  · have same : d = r := by simpa [replace,small] using seen
    exact same ▸ small
  · have large : 3 < r.length := Nat.lt_of_not_ge small
    rw [replace_certified (prepare f,r) large good] at seen
    exact (catalogue_exact ..).mp (List.mem_filter.mp seen).1 |>.1

def rewrite (f : CNF Nat) : CNF Nat :=
  let frame := prepare f
  f.flatMap fun r => replace (frame,r)

theorem replace_exact (f : CNF Nat) (r : Clause Nat) (a : Nat → Bool)
    (base : (BinaryClauseMinimum.background f).eval a = true) : (replace (prepare f,r)).eval a = true ↔ r.eval a = true := by
  unfold replace
  split
  · simp [CNF.eval_cons]
  · simp only
    split
    · rename_i yes
      constructor
      · intro held
        have model : ((prepare f).binary ++ consequences (prepare f,r)).eval a = true := by
          rw [CNF.eval_append,Bool.and_eq_true]
          exact ⟨base,held⟩
        exact certifyWith_sound yes model
      · intro held
        have original : (BinaryClauseMinimum.background f ++ [r]).eval a = true := by
          simp [CNF.eval_append,CNF.eval_cons,base,held]
        exact (CNF.eval_eq_true_iff ..).mpr fun d used => covers_sound (BinaryClauseMinimum.background_thin f)
          (List.mem_filter.mp used).2 a original
    · simp [CNF.eval_cons]

theorem rewrite_exact (f : CNF Nat) (a : Nat → Bool) : (rewrite f).eval a = true ↔ f.eval a = true := by
  let b := BinaryClauseMinimum.background f
  have old : b ⊆ f := fun _ hr => (List.mem_filter.mp hr).1
  have new : b ⊆ rewrite f := by
    intro r used
    have small := BinaryClauseMinimum.background_thin f r used
    exact List.mem_flatMap.mpr ⟨r,old used,by simp [replace,show r.length ≤ 3 by omega]⟩
  have base (g : CNF Nat) (sub : b ⊆ g) (yes : g.eval a = true) : b.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (sub hr)
  constructor
  · intro yes
    exact (CNF.eval_eq_true_iff ..).mpr fun r used => (replace_exact f r a (base _ new yes)).mp
      ((CNF.eval_eq_true_iff ..).mpr fun s hs => (CNF.eval_eq_true_iff ..).mp yes s (List.mem_flatMap.mpr ⟨r,used,hs⟩))
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro s used
    obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp used
    exact (CNF.eval_eq_true_iff ..).mp ((replace_exact f r a (base _ old yes)).mpr
      ((CNF.eval_eq_true_iff ..).mp yes r hr)) s hs

theorem rewrite_sat (f : CNF Nat) : (rewrite f).Satisfiable ↔ f.Satisfiable := exists_congr (rewrite_exact f)

def dispatch (f : CNF Nat) : Option Bool :=
  (PairCofactor.run (rewrite f)).orElse (fun _ =>
    (PairCofactor.run (BoundaryCover.rewrite f)).orElse (fun _ =>
      PairCofactor.run (BoundarySelector.rewrite f)))

theorem dispatch_exact {f : CNF Nat} {b : Bool} (hit : dispatch f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => (PairCofactor.run_exact seen).trans (rewrite_sat _))
    (fun _ seen => BinaryTorsoPath.Mixed.orElse_sound
      (fun _ old => (PairCofactor.run_exact old).trans (BoundaryCover.rewrite_sat _))
      (fun _ old => (PairCofactor.run_exact old).trans (BoundarySelector.rewrite_sat _)) seen) hit

def run (p : List Nat × CNF Nat) : Option Bool := dispatch (SparseClosure.close p)

theorem run_exact {p : List Nat × CNF Nat} {b : Bool} (hit : run p = some b) : b = true ↔ p.2.Satisfiable :=
  (dispatch_exact hit).trans (SparseClosure.close_sat p)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.One
