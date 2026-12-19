import ResidualConditionalHornGroupedAffineQuotientResidual

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 19500
set_option maxHeartbeats 4700000

def selected (f : Rows) : Rows :=
  ((f.filter fun r => r.length == 3).map (fun r => r.take 2)).dedup

theorem selected_count (f : Rows) :
    (selected f).length ≤ (f.filter fun r => r.length == 3).length := by
  unfold selected
  exact (List.dedup_sublist _).length_le.trans_eq (List.length_map ..)

theorem selected_width {f : Rows} {h : Row} (used : h ∈ selected f) : h.length ≤ 2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  simp

theorem selected_offered {f : Rows} {h : Row} (used : h ∈ selected f) : h ∈ heads (layouts f) := by
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨row,width⟩ := List.mem_filter.mp inside
  have three : r.length = 3 := beq_iff_eq.mp width
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> simp [List.length_cons] at three
  exact head_offered row

theorem first_selected {f : Rows} {r : Row} (used : r ∈ f) (wide : r.length = 3) :
    r.take 2 ∈ selected f :=
  List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨used,beq_iff_eq.mpr wide⟩))

def frame (f : Rows) : Rows := binary f ++ selected f

theorem frame_width (f : Rows) : ∀ r ∈ frame f,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with old | chosen
  · exact of_decide_eq_true (List.mem_filter.mp old).2
  · exact selected_width chosen

theorem frame_model {f : Rows} (width : WidthThree f) {a : Nat → Bool}
    (model : (frame f).eval a = true) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r seen
  by_cases small : r.length ≤ 2
  · exact (CNF.eval_eq_true_iff ..).mp model r
      (List.mem_append_left _ (List.mem_filter.mpr ⟨seen,decide_eq_true small⟩))
  · have eq : r.length = 3 := Nat.le_antisymm (width r seen) (Nat.lt_of_not_ge small)
    have front : r.take 2 ∈ frame f := List.mem_append_right _ (first_selected seen eq)
    exact subsumes_sound (subsumes_exact.mpr (List.take_sublist _ _).subset)
      ((CNF.eval_eq_true_iff ..).mp model _ front)

def branchRows (f : Rows) (h : Row) : Rows :=
  full f (layouts f) h ++ binary f

def rewritten (f : Rows) (h : Row) : Rows :=
  (summary (AffineCertificate.extract f) (branchRows f h)).2

theorem split_exact {f : Rows} (width : WidthThree f) :
    f.Satisfiable ↔ (frame f).Satisfiable ∨ ∃ h ∈ selected f, (rewritten f h).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    classical
    by_cases missed : ∃ h ∈ selected f,h.eval a = false
    · obtain ⟨h,offered,off⟩ := missed
      exact Or.inr ⟨h,offered,summary_branch.mpr ⟨a,model,off⟩⟩
    · refine Or.inl ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r used
      rcases List.mem_append.mp used with old | chosen
      · exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mp old).1
      · cases off : r.eval a
        · exact (missed ⟨r,chosen,off⟩).elim
        · rfl
  · rintro (⟨a,base⟩ | ⟨h,_,found⟩)
    · exact ⟨a,frame_model width base⟩
    · obtain ⟨a,model,_⟩ := summary_branch.mp found
      exact ⟨a,model⟩

def agenda (f keys : Rows) : Input :=
  let ls := layouts f
  (AffineCertificate.extract f,binary f,keys.map (fun h => (h,full f ls h)))

def votes (ask : Rows → Option Bool) (f : Rows) : Votes :=
  scanWith ask (agenda f (selected f))

theorem vote_iff {ask : Rows → Option Bool} {f : Rows} {h : Row} {b : Bool} :
    (h,some b) ∈ votes ask f ↔ h ∈ selected f ∧
      inspectWith ask (AffineCertificate.extract f) (branchRows f h) = some b := by
  constructor
  · intro used
    obtain ⟨g,inAgenda,found⟩ := List.mem_map.mp used
    obtain ⟨key,chosen,rfl⟩ := List.mem_map.mp inAgenda
    have same : key = h := congrArg Prod.fst found
    subst key
    exact ⟨chosen,congrArg Prod.snd found⟩
  · rintro ⟨chosen,found⟩
    exact List.mem_map.mpr ⟨_,List.mem_map_of_mem chosen,congrArg (fun v => (h,v)) found⟩

private theorem inspected_exact {ask : Rows → Option Bool} (sound : Sound ask)
    {f : Rows} {h : Row} {b : Bool}
    (hit : inspectWith ask (AffineCertificate.extract f) (branchRows f h) = some b) :
    b = true ↔ (rewritten f h).Satisfiable := by
  have transfer : (branchRows f h).Satisfiable ↔ ∃ a, f.eval a = true ∧ h.eval a = false :=
    exists_congr (fun _ => seeded_exact)
  exact ((inspectWith_exact sound
    (fun _ model => AffineCertificate.extract_holds (seeded_exact.mp model).1) hit).trans
      transfer).trans summary_branch.symm

def conclude (vs : Votes) : Option Bool :=
  if vs.any accepts then some true else if vs.all rejects then some false else none

private theorem conclude_exact {ask : Rows → Option Bool} (sound : Sound ask)
    {f : Rows} (width : WidthThree f) (base : TwoSAT.solve (frame f) = false) {b : Bool}
    (hit : conclude (votes ask f) = some b) : b = true ↔ f.Satisfiable := by
  unfold conclude at hit
  split at hit
  next positive =>
    obtain rfl := (Option.some.inj hit).symm
    obtain ⟨⟨h,answer⟩,used,yes⟩ := List.any_eq_true.mp positive
    have same : answer = some true := beq_iff_eq.mp yes
    subst answer
    obtain ⟨chosen,found⟩ := vote_iff.mp used
    exact ⟨fun _ => (split_exact width).mpr (Or.inr ⟨h,chosen,(inspected_exact sound found).mp rfl⟩),
      fun _ => rfl⟩
  next =>
    split at hit
    next allNo =>
      obtain rfl := (Option.some.inj hit).symm
      refine iff_of_false Bool.false_ne_true ?_
      intro sat
      rcases (split_exact width).mp sat with direct | ⟨h,chosen,model⟩
      · exact Bool.false_ne_true
          (base.symm.trans ((TwoSAT.solve_eq_true_iff _).mpr ⟨frame_width f,direct⟩))
      · let v := (h,inspectWith ask (AffineCertificate.extract f) (branchRows f h))
        have used : v ∈ votes ask f :=
          List.mem_map.mpr ⟨(h,full f (layouts f) h),List.mem_map_of_mem chosen,rfl⟩
        have no : v.2 = some false := beq_iff_eq.mp (List.all_eq_true.mp allNo v used)
        exact Bool.false_ne_true ((inspected_exact sound (h := h) no).mpr model)
    · contradiction

def BranchCoverage (ask : Rows → Option Bool) (f : Rows) : Prop :=
  ∀ h ∈ selected f, (inspectWith ask (AffineCertificate.extract f) (branchRows f h)).isSome = true

theorem conclude_total {ask : Rows → Option Bool} {f : Rows} (covers : BranchCoverage ask f) :
    (conclude (votes ask f)).isSome = true := by
  unfold conclude
  split
  · rfl
  next anyNo =>
    have allNo : (votes ask f).all rejects = true := by
      apply List.all_eq_true.mpr
      intro v used
      obtain ⟨g,inAgenda,rfl⟩ := List.mem_map.mp used
      obtain ⟨h,chosen,rfl⟩ := List.mem_map.mp inAgenda
      change h ∈ selected f at chosen
      generalize answer : inspectWith ask (AffineCertificate.extract f) (branchRows f h) = outcome
      cases outcome with
      | none =>
        have covered := covers h chosen
        simp [answer] at covered
      | some b =>
        cases b
        · exact beq_iff_eq.mpr answer
        · exact (anyNo (List.any_eq_true.mpr ⟨_,vote_iff.mpr ⟨chosen,answer⟩,rfl⟩)).elim
    rw [ite_eq_left allNo]
    rfl

def start (ask : Rows → Option Bool) (f keys : Rows) : Option Bool :=
  if TwoSAT.solve (binary f ++ keys) then some true else conclude (scanWith ask (agenda f keys))

def attemptWith (ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then start ask f (selected f) else none

theorem attemptWith_exact {ask : Rows → Option Bool} (sound : Sound ask)
    {f : Rows} {b : Bool} (answer : attemptWith ask f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold attemptWith at answer
  split at answer
  next valid =>
    have width : WidthThree f := fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
    change b = true ↔ WidthThree f ∧ f.Satisfiable
    rw [and_iff_right width]
    change (if TwoSAT.solve (frame f) then some true else conclude (votes ask f)) = some b at answer
    split at answer
    next yes =>
      obtain rfl := (Option.some.inj answer).symm
      obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
      exact ⟨fun _ => ⟨a,frame_model width model⟩,fun _ => rfl⟩
    next no => exact conclude_exact sound width (Bool.eq_false_iff.mpr no) answer
  · contradiction

theorem attemptWith_total {ask : Rows → Option Bool} {f : Rows} (width : WidthThree f)
    (covers : TwoSAT.solve (frame f) = false → BranchCoverage ask f) :
    (attemptWith ask f).isSome = true := by
  unfold attemptWith
  rw [ite_eq_left (List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr)))]
  change (if TwoSAT.solve (frame f) then some true else conclude (votes ask f)).isSome = true
  split
  · rfl
  next no => exact conclude_total (covers (Bool.eq_false_iff.mpr no))

def solveWith (ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  (attemptWith ask f).orElse (fun _ => Residual.solveWith ask f)

theorem solveWith_exact {ask : Rows → Option Bool} (sound : Sound ask)
    {f : Rows} {b : Bool} (hit : solveWith ask f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases first : attemptWith ask f with
  | none => exact Residual.solveWith_exact sound (by simpa [solveWith,first] using hit)
  | some c => exact attemptWith_exact sound (first.trans (by simpa [solveWith,first] using hit))

theorem solveWith_retains {ask : Rows → Option Bool} (sound : Sound ask)
    {f : Rows} {b : Bool} (old : Residual.solveWith ask f = some b) :
    solveWith ask f = some b := by
  cases first : attemptWith ask f with
  | none => simpa [solveWith,first] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr
      ((attemptWith_exact sound first).trans (Residual.solveWith_exact sound old).symm)
    subst c
    simp [solveWith,first]

def solve (f : Rows) : Option Bool := solveWith Orientation.decideHorn f

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := solveWith_exact horn_sound hit

#print axioms selected_count
#print axioms selected_offered
#print axioms frame_model
#print axioms split_exact
#print axioms vote_iff
#print axioms conclude_total
#print axioms attemptWith_exact
#print axioms attemptWith_total
#print axioms solveWith_exact
#print axioms solveWith_retains
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover
