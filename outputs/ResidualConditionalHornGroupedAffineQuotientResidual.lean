import ResidualConditionalHornGroupedAffineQuotientExact
import ResidualHornOrientation

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

def Sound (ask : Rows → Option Bool) : Prop :=
  ∀ ⦃f : Rows⦄ ⦃b : Bool⦄, ask f = some b → (b = true ↔ f.Satisfiable)

def inspectWith (ask : Rows → Option Bool) (es : XORSAT.System) (f : Rows) : Option Bool :=
  let p := summary es f
  (inspectBoard p).orElse (fun _ => ask p.2)

theorem inspectWith_retains {ask : Rows → Option Bool} {es : XORSAT.System} {f : Rows} {b : Bool}
    (hit : inspect es f = some b) : inspectWith ask es f = some b := by
  change inspectBoard (summary es f) = some b at hit
  simp [inspectWith,hit]

theorem inspectWith_exact {ask : Rows → Option Bool} (safe : Sound ask)
    {es : XORSAT.System} {f : Rows} {b : Bool}
    (known : ∀ a, f.eval a = true → es.Holds a) (hit : inspectWith ask es f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : inspect es f with
  | none =>
    change inspectBoard (summary es f) = none at first
    exact (safe (by simpa [inspectWith,first] using hit)).trans (summary_exact known)
  | some c =>
    have same : c = b := Option.some.inj ((inspectWith_retains first).symm.trans hit)
    subst b
    cases c
    · refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,model⟩
      exact blocked_sound (inspect_reject.mp first) (known a model) model
    · exact ⟨fun _ => inspect_accepts first,fun _ => rfl⟩

def scanWith (ask : Rows → Option Bool) (p : Input) : Votes :=
  p.2.2.map (fun g => (g.1,inspectWith ask p.1 (g.2 ++ p.2.1)))

theorem vote_retains {ask : Rows → Option Bool} {p : Input} {h : Row} {b : Bool}
    (listed : (h,some b) ∈ scan p) : (h,some b) ∈ scanWith ask p := by
  obtain ⟨g,used,hit⟩ := List.mem_map.mp listed
  refine List.mem_map.mpr ⟨g,used,?_⟩
  have name : g.1 = h := congrArg (fun v : Row × Option Bool => v.1) hit
  have answer : inspect p.1 (g.2 ++ p.2.1) = some b := congrArg Prod.snd hit
  exact Prod.ext name (inspectWith_retains answer)

theorem accepts_retains {ask : Rows → Option Bool} {p : Input} (hit : (scan p).any accepts = true) :
    (scanWith ask p).any accepts = true := by
  obtain ⟨⟨h,result⟩,listed,yes⟩ := List.any_eq_true.mp hit
  have eq : result = some true := beq_iff_eq.mp yes
  subst result
  exact List.any_eq_true.mpr ⟨_,vote_retains listed,rfl⟩

theorem denials_subset (ask : Rows → Option Bool) (p : Input) :
    denials (scan p) ⊆ denials (scanWith ask p) := by
  intro h used
  obtain ⟨⟨name,result⟩,kept,rfl⟩ := List.mem_map.mp used
  obtain ⟨listed,no⟩ := List.mem_filter.mp kept
  have eq : result = some false := beq_iff_eq.mp no
  subst result
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨vote_retains listed,rfl⟩,rfl⟩

private theorem vote_branch {ask : Rows → Option Bool} (safe : Sound ask)
    {f : Rows} {h : Row} {b : Bool} (hit : (h,some b) ∈ scanWith ask (setup f)) :
    b = true ↔ ∃ a, f.eval a = true ∧ h.eval a = false := by
  obtain ⟨g,listed,id⟩ := List.mem_map.mp hit
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp listed
  have eq : key = h := congrArg Prod.fst id
  subst key
  have answer :
      inspectWith ask (AffineCertificate.extract f) (full f (layouts f) h ++ binary f) = some b :=
    congrArg Prod.snd id
  exact (inspectWith_exact safe (fun _ model => AffineCertificate.extract_holds (seeded_exact.mp model).1)
    answer).trans (exists_congr (fun _ => seeded_exact))

theorem with_accepts {ask : Rows → Option Bool} (safe : Sound ask)
    {f : Rows} (yes : (scanWith ask (setup f)).any accepts = true) : f.Satisfiable := by
  obtain ⟨⟨h,result⟩,listed,hit⟩ := List.any_eq_true.mp yes
  have eq : result = some true := beq_iff_eq.mp hit
  subst result
  obtain ⟨a,model,_⟩ := (vote_branch safe listed).mp rfl
  exact ⟨a,model⟩

theorem offers {ask : Rows → Option Bool} {f : Rows} {h : Row} {b : Bool}
    (listed : h ∈ heads (layouts f))
    (hit : inspectWith ask (AffineCertificate.extract f) (full f (layouts f) h ++ binary f) = some b) :
    (h,some b) ∈ scanWith ask (setup f) :=
  List.mem_map.mpr ⟨(h,full f (layouts f) h),List.mem_map_of_mem listed,
    congrArg (fun v => (h,v)) hit⟩

def updatedWith (ask : Rows → Option Bool) (f : Rows) : Rows :=
  binary f ++ denials (scanWith ask (setup f))

theorem updatedWith_sound {ask : Rows → Option Bool} (safe : Sound ask)
    {f : Rows} {a : Nat → Bool} (model : f.eval a = true) : (updatedWith ask f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with original | learned
  · exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp original).1
  · obtain ⟨⟨h,result⟩,kept,rfl⟩ := List.mem_map.mp learned
    obtain ⟨listed,rejected⟩ := List.mem_filter.mp kept
    have eq : result = some false := beq_iff_eq.mp rejected
    subst result
    cases off : h.eval a
    · exact (Bool.false_ne_true ((vote_branch safe listed).mpr ⟨a,model,off⟩)).elim
    · rfl

theorem updatedWith_width (ask : Rows → Option Bool) (f : Rows) :
    ∀ r ∈ updatedWith ask f,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with original | learned
  · exact of_decide_eq_true (List.mem_filter.mp original).2
  · obtain ⟨v,kept,rfl⟩ := List.mem_map.mp learned
    obtain ⟨g,inScan,rfl⟩ := List.mem_map.mp (List.mem_filter.mp kept).1
    obtain ⟨h,listed,rfl⟩ := List.mem_map.mp inScan
    exact head_width listed

private theorem remaining_subset {f old new : Rows} (sub : old ⊆ new) :
    remaining f new ⊆ remaining f old := by
  intro r used
  obtain ⟨inSource,kept⟩ := List.mem_filter.mp used
  apply List.mem_filter.mpr
  refine ⟨inSource,?_⟩
  cases found : old.any (fun q => subsumes q r)
  · rfl
  · obtain ⟨q,listed,hit⟩ := List.any_eq_true.mp found
    have contradiction' : new.any (fun q => subsumes q r) = true :=
      List.any_eq_true.mpr ⟨q,sub listed,hit⟩
    rw [contradiction'] at kept
    contradiction

theorem finish_admits_superset {f old new : Rows} {b : Bool} (sub : old ⊆ new)
    (thin : ∀ r ∈ new,r.length ≤ 2) (hit : finish f old = some b) :
    (finish f new).isSome = true := by
  cases newSolved : TwoSAT.solve new
  · simp [finish,newSolved]
  · obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp newSolved).2
    have oldModel : old.eval a = true := (CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (sub hr))
    have oldSolved : TwoSAT.solve old = true :=
      (TwoSAT.solve_eq_true_iff _).mpr ⟨fun r hr => thin r (sub hr),⟨a,oldModel⟩⟩
    rw [finish,ite_eq_left oldSolved] at hit
    change (if (reduced f old).all (fun r => decide (r.length ≤ 2))
      then some (TwoSAT.solve (reduced f old)) else none) = some b at hit
    have oldThin : (reduced f old).all (fun r => decide (r.length ≤ 2)) = true := by
      split at hit
      · assumption
      · contradiction
    have subRemain := remaining_subset (f := f) sub
    have newThin : (reduced f new).all (fun r => decide (r.length ≤ 2)) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      rcases List.mem_append.mp hr with inNew | inRest
      · exact decide_eq_true (thin r inNew)
      · exact List.all_eq_true.mp oldThin r (List.mem_append_right _ (subRemain inRest))
    rw [finish,ite_eq_left newSolved]
    change (if (reduced f new).all (fun r => decide (r.length ≤ 2))
      then some (TwoSAT.solve (reduced f new)) else none).isSome = true
    rw [ite_eq_left newThin]
    rfl

def attemptWith (ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    let p := setup f
    route f p.2.1 (scanWith ask p)
  else none

theorem attemptWith_exact {ask : Rows → Option Bool} (safe : Sound ask)
    {f : Rows} {b : Bool} (hit : attemptWith ask f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold attemptWith at hit
  split at hit
  next valid =>
    have width : WidthThree f := fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
    change b = true ↔ WidthThree f ∧ f.Satisfiable
    rw [and_iff_right width]
    change (if (scanWith ask (setup f)).any accepts then some true
      else finish f (updatedWith ask f)) = some b at hit
    split at hit
    next yes =>
      obtain rfl := (Option.some.inj hit).symm
      exact ⟨fun _ => with_accepts safe yes,fun _ => rfl⟩
    next =>
      change finish f (updatedWith ask f) = some b at hit
      unfold finish at hit
      split at hit
      · exact (TwoTerminal.finishBinary_sound hit).trans (exists_congr (fun _ =>
          FusionClosure.reduced_exact (updatedWith_sound safe)))
      next no =>
        obtain rfl := (Option.some.inj hit).symm
        refine iff_of_false Bool.false_ne_true ?_
        rintro ⟨a,model⟩
        exact no ((TwoSAT.solve_eq_true_iff _).mpr
          ⟨updatedWith_width ask f,⟨a,updatedWith_sound safe model⟩⟩)
  · contradiction

theorem attemptWith_admits {ask : Rows → Option Bool} {f : Rows} {b : Bool}
    (old : ExactCofactor.attempt f = some b) : (attemptWith ask f).isSome = true := by
  unfold ExactCofactor.attempt at old
  unfold attemptWith
  split at old
  next width =>
    rw [ite_eq_left width]
    change (if (scan (setup f)).any accepts then some true
      else finish f (binary f ++ denials (scan (setup f)))) = some b at old
    change (if (scanWith ask (setup f)).any accepts then some true
      else finish f (updatedWith ask f)).isSome = true
    split
    · rfl
    next missed =>
      split at old
      next yes => exact (missed (accepts_retains yes)).elim
      next =>
        apply finish_admits_superset (b := b) ?_ (updatedWith_width ask f) old
        intro r hr
        rcases List.mem_append.mp hr with base | learnt
        · exact List.mem_append_left _ base
        · exact List.mem_append_right _ (denials_subset ask _ learnt)
  · contradiction

def solveWith (ask : Rows → Option Bool) (f : Rows) : Option Bool :=
  (attemptWith ask f).orElse (fun _ => Compact.solve f)

theorem solves_of_binary_refutation {ask : Rows → Option Bool} (safe : Sound ask)
    {f : Rows} (width : f.all (fun r => decide (r.length ≤ 3)) = true)
    (no : TwoSAT.solve (updatedWith ask f) = false) : solveWith ask f = some false := by
  have voteNo : ¬ (scanWith ask (setup f)).any accepts = true := by
    intro yes
    obtain ⟨a,model⟩ := with_accepts safe yes
    exact Bool.false_ne_true (no.symm.trans ((TwoSAT.solve_eq_true_iff _).mpr
      ⟨updatedWith_width ask f,⟨a,updatedWith_sound safe model⟩⟩))
  have rejected : finish f (updatedWith ask f) = some false := by
    unfold finish
    exact ite_eq_right (fun hit => Bool.false_ne_true (no.symm.trans hit))
  have routeDone : route f (binary f) (scanWith ask (setup f)) = some false :=
    (ite_eq_right voteNo).trans rejected
  have done : attemptWith ask f = some false := (ite_eq_left width).trans routeDone
  exact congrArg (fun v : Option Bool => v.orElse (fun _ => Compact.solve f)) done

theorem solveWith_exact {ask : Rows → Option Bool} (safe : Sound ask)
    {f : Rows} {b : Bool} (answer : solveWith ask f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases done : attemptWith ask f with
  | none => exact Compact.solve_exact (by simpa [solveWith,done] using answer)
  | some c => exact attemptWith_exact safe (done.trans (by simpa [solveWith,done] using answer))

theorem solveWith_retains {ask : Rows → Option Bool} (safe : Sound ask)
    {f : Rows} {b : Bool} (old : ExactCofactor.solve f = some b) : solveWith ask f = some b := by
  cases done : attemptWith ask f with
  | none =>
    cases first : ExactCofactor.attempt f with
    | none => simpa [ExactCofactor.solve,first,solveWith,done] using old
    | some c =>
      have admitted := attemptWith_admits (ask := ask) first
      simp [done] at admitted
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr
      ((attemptWith_exact safe done).trans (ExactCofactor.solve_exact old).symm)
    subst c
    simp [solveWith,done]

theorem horn_sound : Sound Orientation.decideHorn :=
  fun {f b} hit => ((Orientation.decideHorn_spec f b).mp hit).2

def solve (f : Rows) : Option Bool := solveWith Orientation.decideHorn f

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := solveWith_exact horn_sound hit

theorem solve_retains {f : Rows} {b : Bool} (old : ExactCofactor.solve f = some b) :
    solve f = some b := solveWith_retains horn_sound old

#print axioms inspectWith_exact
#print axioms denials_subset
#print axioms updatedWith_sound
#print axioms finish_admits_superset
#print axioms attemptWith_admits
#print axioms solveWith_exact
#print axioms solveWith_retains
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual
