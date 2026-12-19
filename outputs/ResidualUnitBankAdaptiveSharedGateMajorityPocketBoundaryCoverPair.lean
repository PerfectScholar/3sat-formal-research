import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverOneNative

/-! Check two surviving rows together using the implication table of
their shared binary background. Diagonal pairs include one-row checks. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair

open Cslib.Logic.PL Cslib.Complexity
open Shortening (Lit Binary)
open ProjectionWidth ProjectionWidth.RelativeBorder
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes)

set_option maxHeartbeats 1500000

def incompatible (p : Oracle × Clause Nat × Clause Nat) : Bool :=
  p.2.1.all fun l => p.2.2.all fun m => precedes p.1 l m.negate

theorem incompatible_iff {f : CNF Nat} (thin : Binary f) (d e : Clause Nat) :
    incompatible (build f,d,e) = true ↔ ¬ (f ++ [d,e]).Satisfiable := by
  constructor
  · intro all model
    obtain ⟨a,ha⟩ := model
    obtain ⟨base,hd,he⟩ : f.eval a = true ∧ d.eval a = true ∧ e.eval a = true := by
      simpa [CNF.eval_append,CNF.eval_cons,Bool.and_eq_true] using ha
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp hd
    obtain ⟨m,hm,off⟩ := (Clause.eval_eq_true_iff ..).mp he
    have impossible := List.all_eq_true.mp (List.all_eq_true.mp all l hl) m hm
    exact ((BinaryClauseMinimum.negated_value a m).mp
      ((BinaryClauseMinimum.table_exact thin l m.negate).mp impossible a base on)) off
  · intro no
    apply List.all_eq_true.mpr
    intro l hl
    apply List.all_eq_true.mpr
    intro m hm
    apply (BinaryClauseMinimum.table_exact thin l m.negate).mpr
    by_contra compatible
    obtain ⟨a,base,fits⟩ := BinaryClauseMinimum.pair_live.mpr compatible
    have hd := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,fits _ (by simp)⟩
    have he := (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,fits _ (by simp)⟩
    exact no ⟨a,by simp [CNF.eval_append,CNF.eval_cons,base,hd,he]⟩

def extras (g : CNF Nat) : CNF Nat := g.filter fun d => !HornHull.isBinary d

theorem mem_extras {g : CNF Nat} {d : Clause Nat} : d ∈ extras g ↔ d ∈ g ∧ 2 < d.length := by
  simp [extras,HornHull.isBinary,not_le]

def scan (p : CNF Nat × Oracle) : Bool :=
  p.1.any fun d => p.1.any fun e => incompatible (p.2,d,e)

def checkWith (p : CNF Nat × CNF Nat) : Bool :=
  if TwoSAT.solve p.2 then scan (p.1,build p.2) else true

def check (g : CNF Nat) : Bool := checkWith (extras g,HornHull.binaryPart g)

theorem check_iff (g : CNF Nat) : check g = true ↔
    ¬ (HornHull.binaryPart g).Satisfiable ∨
    ∃ d ∈ extras g, ∃ e ∈ extras g, ¬ ((HornHull.binaryPart g) ++ [d,e]).Satisfiable := by
  let b := HornHull.binaryPart g
  have thin : Binary b := Obstruction.binary_width g
  change checkWith (extras g,b) = true ↔ ¬ b.Satisfiable ∨
    ∃ d ∈ extras g, ∃ e ∈ extras g, ¬ (b ++ [d,e]).Satisfiable
  cases h : TwoSAT.solve b
  · have empty : ¬ b.Satisfiable := fun model => Bool.false_ne_true
      (h.symm.trans ((TwoSAT.solve_eq_true_iff _).mpr ⟨thin,model⟩))
    simp [checkWith,h,empty]
  · have model := ((TwoSAT.solve_eq_true_iff _).mp h).2
    have go : checkWith (extras g,b) = scan (extras g,build b) := by simp [checkWith,h]
    rw [go]
    simp only [scan,List.any_eq_true,model,not_true_eq_false,false_or,incompatible_iff thin]

private theorem sat_of_subset {f g : CNF Nat} (sub : f ⊆ g) : g.Satisfiable → f.Satisfiable := by
  rintro ⟨a,model⟩
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (sub hr)⟩

theorem check_sound {g : CNF Nat} (good : check g = true) : ¬ g.Satisfiable := by
  have sub : HornHull.binaryPart g ⊆ g := fun _ hr => (List.mem_filter.mp hr).1
  rcases (check_iff g).mp good with no | ⟨d,hd,e,he,no⟩
  · exact no ∘ sat_of_subset sub
  · have included : HornHull.binaryPart g ++ [d,e] ⊆ g := by
      intro r hr
      rcases List.mem_append.mp hr with old | more
      · exact sub old
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at more
        exact more.elim (fun eq => eq ▸ (mem_extras.mp hd).1) (fun eq => eq ▸ (mem_extras.mp he).1)
    exact no ∘ sat_of_subset included

theorem check_mono {f g : CNF Nat} (sub : f ⊆ g) (good : check f = true) : check g = true := by
  have bSub : HornHull.binaryPart f ⊆ HornHull.binaryPart g := fun _ hr =>
    List.mem_filter.mpr ⟨sub (List.mem_filter.mp hr).1,(List.mem_filter.mp hr).2⟩
  have eSub : extras f ⊆ extras g := fun _ hr => mem_extras.mpr ⟨sub (mem_extras.mp hr).1,(mem_extras.mp hr).2⟩
  apply (check_iff g).mpr
  rcases (check_iff f).mp good with no | ⟨d,hd,e,he,no⟩
  · exact .inl (no ∘ sat_of_subset bSub)
  · refine .inr ⟨d,eSub hd,e,eSub he,no ∘ sat_of_subset ?_⟩
    intro r hr
    exact (List.mem_append.mp hr).elim (fun hb => List.mem_append_left _ (bSub hb)) (List.mem_append_right _)

theorem check_accepts_one {g : CNF Nat} (good : One.check g = true) : check g = true := by
  apply (check_iff g).mpr
  rcases (One.check_iff g).mp good with no | ⟨d,hd,no⟩
  · exact .inl no
  · by_cases thin : d.length ≤ 2
    · left
      have sub : HornHull.binaryPart g ++ [d] ⊆ HornHull.binaryPart g := by
        intro r hr
        rcases List.mem_append.mp hr with old | single
        · exact old
        · obtain rfl := List.mem_singleton.mp single
          exact List.mem_filter.mpr ⟨hd,decide_eq_true thin⟩
      exact no ∘ sat_of_subset sub
    · refine .inr ⟨d,mem_extras.mpr ⟨hd,Nat.lt_of_not_ge thin⟩,d,mem_extras.mpr ⟨hd,Nat.lt_of_not_ge thin⟩,
        no ∘ sat_of_subset ?_⟩
      intro r hr
      exact (List.mem_append.mp hr).elim (List.mem_append_left _) (fun single =>
        List.mem_append_right _ (List.mem_cons_of_mem _ single))

theorem exact_with_two {g : CNF Nat} {d e : Clause Nat} (hd : d ∈ extras g) (he : e ∈ extras g)
    (cover : extras g ⊆ [d,e]) : check g = true ↔ ¬ g.Satisfiable := by
  refine ⟨check_sound,fun no => (check_iff g).mpr (.inr ⟨d,hd,e,he,no ∘ sat_of_subset ?_⟩)⟩
  intro r hr
  by_cases thin : r.length ≤ 2
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hr,decide_eq_true thin⟩)
  · exact List.mem_append_right _ (cover (mem_extras.mpr ⟨hr,Nat.lt_of_not_ge thin⟩))

def certifyWith (p : (Frame × Clause Nat) × CNF Nat) : Bool :=
  check ((p.1.1.binary ++ p.2).restrictList (pins p.1.2))

def certify (p : Frame × Clause Nat) : Bool := certifyWith (p,One.consequences p)

theorem restrict_eval_of_agrees (f : CNF Nat) (ps : Clause Nat) (a : Nat → Bool)
    (agrees : ∀ l ∈ ps,a l.1 = l.2) : (f.restrictList ps).eval a = f.eval a := by
  induction ps generalizing f with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.restrictList_cons,ih _ (fun t ht => agrees t (List.mem_cons_of_mem _ ht)),
      CNF.eval_restrict_of_eq (agrees l List.mem_cons_self)]

theorem certifyWith_sound {p : Frame × Clause Nat} {h : CNF Nat}
    (good : certifyWith (p,h) = true) {a : Nat → Bool}
    (model : (p.1.binary ++ h).eval a = true) : p.2.eval a = true := by
  by_contra miss
  have fits := (BinaryClauseMinimum.false_iff_fits a p.2).mp (Bool.eq_false_iff.mpr miss)
  exact check_sound good ⟨a,(restrict_eval_of_agrees _ _ a fits).trans model⟩

theorem certificate_from_subset {p : Frame × Clause Nat} {s : CNF Nat}
    (sub : s ⊆ One.consequences p) (good : certifyWith (p,s) = true) : certify p = true :=
  check_mono (Probe.SupportClosure.LinearSeeds.restrictList_mono
    (fun _ hr => (List.mem_append.mp hr).elim (List.mem_append_left _) (fun hm => List.mem_append_right _ (sub hm))) _) good

theorem accepts_previous {p : Frame × Clause Nat} (good : One.certify p = true) : certify p = true :=
  check_accepts_one good

def replace (p : Frame × Clause Nat) : CNF Nat :=
  if p.2.length ≤ 3 then [p.2] else
    let h := One.consequences p
    if certifyWith (p,h) then h else [p.2]

theorem replace_certified (p : Frame × Clause Nat) (long : 3 < p.2.length) (good : certify p = true) :
    replace p = One.consequences p := by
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
  by_cases small : r.length ≤ 3
  · simp [replace,small,CNF.eval_cons]
  · by_cases good : certify (prepare f,r) = true
    · have large : 3 < r.length := Nat.lt_of_not_ge small
      rw [replace_certified _ large good]
      constructor
      · intro held
        have model : ((prepare f).binary ++ One.consequences (prepare f,r)).eval a = true := by
          rw [CNF.eval_append,Bool.and_eq_true]
          exact ⟨base,held⟩
        exact certifyWith_sound good model
      · intro held
        have original : (BinaryClauseMinimum.background f ++ [r]).eval a = true := by
          simp [CNF.eval_append,CNF.eval_cons,base,held]
        exact (CNF.eval_eq_true_iff ..).mpr fun d used => covers_sound (BinaryClauseMinimum.background_thin f)
          (List.mem_filter.mp used).2 a original
    · unfold certify at good
      simp [replace,small,good,CNF.eval_cons]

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
  (PairCofactor.run (rewrite f)).orElse (fun _ => One.dispatch f)

theorem dispatch_exact {f : CNF Nat} {b : Bool} (hit : dispatch f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => (PairCofactor.run_exact seen).trans (rewrite_sat _))
    (fun _ seen => One.dispatch_exact seen) hit

def run (p : List Nat × CNF Nat) : Option Bool := dispatch (SparseClosure.close p)

theorem run_exact {p : List Nat × CNF Nat} {b : Bool} (hit : run p = some b) : b = true ↔ p.2.Satisfiable :=
  (dispatch_exact hit).trans (SparseClosure.close_sat p)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair
