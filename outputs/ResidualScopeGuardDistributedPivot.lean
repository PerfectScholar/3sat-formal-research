import ResidualScopeGuardCollectiveCut
import ResidualScopeGuardPrivateNative
import ResidualJointPhaseHullNative

/-! Project each local pivot's two phases before combining independent private names. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Distributed

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Agree Projects)

abbrev Network := CNF Nat × List (CNF Nat)
abbrev Query := CNF Nat × List Nat

def live (q : Query) : List Nat := q.2.filter q.1.distinctVars.contains

theorem live_mem {q : Query} {v : Nat} : v ∈ live q ↔ v ∈ q.2 ∧ v ∈ q.1.vars := by
  simp [live,CNF.mem_distinctVars]

def binaryProject (q : Query) : CNF Nat := GuardPrivate.summary q.1 (live q)

theorem binaryProject_exact {q : Query} (small : LocalBinary.Binary q.1) (a : Nat → Bool) :
    (binaryProject q).eval a = true ↔ Projects q.1 q.2 a := by
  rw [binaryProject,GuardPrivate.summary_exact small (fun _ h => (live_mem.mp h).2)]
  constructor
  · rintro ⟨b,sat,agrees⟩
    let w (v : Nat) := if v ∈ q.1.vars then b v else a v
    have same : q.1.eval w = q.1.eval b :=
      CNF.eval_congr fun v h => ite_eq_left h
    refine ⟨w,same.trans sat,?_⟩
    intro v requested
    by_cases active : v ∈ q.1.vars
    · exact (ite_eq_left active).trans (agrees v (live_mem.mpr ⟨requested,active⟩))
    · exact ite_eq_right active
  · rintro ⟨b,sat,agrees⟩
    exact ⟨b,sat,fun v h => agrees v (live_mem.mp h).1⟩

theorem binaryProject_row {q : Query} {r : Clause Nat} (used : r ∈ binaryProject q) :
    r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ q.2 :=
  ⟨(GuardPrivate.summary_row used).1,fun l h => (live_mem.mp ((GuardPrivate.summary_row used).2 l h)).1⟩

def phase (f : CNF Nat) (v : Nat) (b : Bool) : CNF Nat :=
  let q := LocalBinary.start f
  q.1 ++ CommonPivot.branch q.2 v b

theorem phase_exact (f : CNF Nat) (v : Nat) (b : Bool) (a : Nat → Bool) :
    (phase f v b).eval a = true ↔ a v = b ∧ f.eval a = true := by
  rw [← Bool.eq_iff_iff.mp (LocalBinary.start_eval f a)]
  simp only [phase,LocalBinary.output,CNF.eval_append,Bool.and_eq_true,CommonPivot.branch_eval]
  exact ⟨fun ⟨h,p,t⟩ => ⟨p,h,t⟩,fun ⟨p,h,t⟩ => ⟨h,p,t⟩⟩

theorem phase_binary {f : CNF Nat} {v : Nat} (shape : BatchBinary.shape (LocalBinary.start f) = true)
    (common : CommonPivot.common (LocalBinary.start f).2 v = true) (b : Bool) :
    LocalBinary.Binary (phase f v b) := by
  obtain ⟨head,tail⟩ := (BatchBinary.shape_iff _).mp shape
  intro r hr
  exact (List.mem_append.mp hr).elim (head r) (CommonPivot.branch_binary common (fun s hs => (tail s hs).le) b r)

def views (q : Query) (v : Nat) : List (CNF Nat) :=
  [binaryProject (phase q.1 v false,q.2),binaryProject (phase q.1 v true,q.2)]

theorem views_exact {q : Query} {v : Nat} (shape : BatchBinary.shape (LocalBinary.start q.1) = true)
    (common : CommonPivot.common (LocalBinary.start q.1).2 v = true) (a : Nat → Bool) :
    (∃ f ∈ views q v, f.eval a = true) ↔ Projects q.1 q.2 a := by
  constructor
  · rintro ⟨f,used,model⟩
    have fromPhase (b : Bool) (good : (binaryProject (phase q.1 v b,q.2)).eval a = true) :
        Projects q.1 q.2 a := by
      obtain ⟨w,sat,same⟩ := (binaryProject_exact (phase_binary shape common b) a).mp good
      exact ⟨w,((phase_exact q.1 v b w).mp sat).2,same⟩
    simp only [views,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact fromPhase false model
    · exact fromPhase true model
  · rintro ⟨w,model,same⟩
    let b := w v
    have pass := (binaryProject_exact (q := (phase q.1 v b,q.2)) (phase_binary shape common b) a).mpr
      ⟨w,(phase_exact q.1 v b w).mpr ⟨rfl,model⟩,same⟩
    cases h : b
    · exact ⟨binaryProject (phase q.1 v false,q.2),by simp [views],by simpa only [h] using pass⟩
    · exact ⟨binaryProject (phase q.1 v true,q.2),by simp [views],by simpa only [h] using pass⟩

def projectOne (q : Query) : Option (CNF Nat) :=
  let s := LocalBinary.start q.1
  if BatchBinary.shape s then
    if s.2.isEmpty then some (binaryProject q)
    else (CommonPivot.find s.2).bind (fun l => JointPhaseHull.checked (views q l.1))
  else none

private theorem binary_of_empty {f : CNF Nat} (zero : (LocalBinary.start f).2.isEmpty = true) :
    LocalBinary.Binary f := by
  have no : (LocalBinary.start f).2 = [] := List.isEmpty_iff.mp zero
  intro r hr
  by_contra large
  have inside : r ∈ (LocalBinary.start f).2 := List.mem_filter.mpr ⟨hr,by simp [LocalBinary.isBinary,large]⟩
  simp [no] at inside

theorem projectOne_sound {q : Query} {g : CNF Nat} (result : projectOne q = some g) :
    (∀ r ∈ g, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ q.2) ∧
      ∀ a, g.eval a = true ↔ Projects q.1 q.2 a := by
  dsimp only [projectOne] at result
  split at result
  · rename_i shape
    split at result
    · rename_i empty
      have eq := Option.some.inj result
      subst g
      exact ⟨fun _ h => binaryProject_row h,binaryProject_exact (binary_of_empty empty)⟩
    · cases found : CommonPivot.find (LocalBinary.start q.1).2 with
      | none => simp [found] at result
      | some l =>
        have checked : JointPhaseHull.checked (views q l.1) = some g := by simpa [found] using result
        refine ⟨?_,fun a => (JointPhaseHull.checked_exact checked a).trans
          (views_exact shape (CommonPivot.find_sound found) a)⟩
        intro r hr
        have inHull := (JointPhaseHull.checked_sublist checked).subset hr
        refine ⟨JointPhaseHull.hull_binary r inHull,?_⟩
        intro k hk
        obtain ⟨f,inViews,lit⟩ := JointPhaseHull.vocabulary_spec.mp (JointPhaseHull.hull_literals inHull hk)
        obtain ⟨d,used,present⟩ := List.mem_flatten.mp lit
        simp only [views,List.mem_cons,List.not_mem_nil,or_false] at inViews
        rcases inViews with rfl | rfl <;> exact (binaryProject_row used).2 k present
  · contradiction

theorem projectOne_complete {q : Query}
    (shape : BatchBinary.shape (LocalBinary.start q.1) = true)
    (pivot : (LocalBinary.start q.1).2.isEmpty = true ∨
      ∃ v, CommonPivot.common (LocalBinary.start q.1).2 v = true)
    {g : CNF Nat} (binary : LocalBinary.Binary g)
    (projected : ∀ a, g.eval a = true ↔ Projects q.1 q.2 a) :
    (projectOne q).isSome = true := by
  cases empty : (LocalBinary.start q.1).2.isEmpty with
  | true => simp [projectOne,shape,empty]
  | false =>
    obtain ⟨v,common⟩ := pivot.resolve_left (by simp [empty])
    have pending : (LocalBinary.start q.1).2 ≠ [] := by
      intro zero
      simp [zero] at empty
    obtain ⟨r,rs,asCons⟩ := List.exists_cons_of_ne_nil pending
    have found : (CommonPivot.find (LocalBinary.start q.1).2).isSome = true := by
      rw [asCons]
      apply CommonPivot.find_exists (v := v)
      rwa [← asCons]
    cases got : CommonPivot.find (LocalBinary.start q.1).2 with
    | none => simp [got] at found
    | some l =>
      have shared := CommonPivot.find_sound got
      have all : ∀ f ∈ views q l.1, LocalBinary.Binary f := by
        intro f used r hr
        simp only [views,List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl <;> exact (binaryProject_row hr).1
      have exactView (a : Nat → Bool) := (projected a).trans (views_exact shape shared a).symm
      have good := JointPhaseHull.checked_complete (fs := views q l.1) (by simp [views]) all binary exactView
      simpa [projectOne,shape,empty,got] using good

def outside (p : Network) (f : CNF Nat) : CNF Nat := p.1 ++ (p.2.filter fun g => g != f).flatten

def boundary (p : Network) (f : CNF Nat) : List Nat := GuardPrivate.shared f (outside p f)

theorem boundary_mem {p : Network} {f : CNF Nat} {v : Nat} :
    v ∈ boundary p f ↔ v ∈ f.vars ∧
      (v ∈ p.1.vars ∨ ∃ g ∈ p.2, g ≠ f ∧ v ∈ g.vars) := by
  have outsideVars : v ∈ (outside p f).vars ↔
      v ∈ p.1.vars ∨ ∃ g ∈ p.2, g ≠ f ∧ v ∈ g.vars := by
    simp only [CNF.mem_vars,outside,List.mem_append,List.mem_flatten,List.mem_filter,ne_eq,bne_iff_ne]
    constructor
    · rintro ⟨r,home | ⟨g,⟨group,diff⟩,row⟩,s,lit⟩
      · exact Or.inl ⟨r,home,s,lit⟩
      · exact Or.inr ⟨g,group,diff,r,row,s,lit⟩
    · rintro (⟨r,home,s,lit⟩ | ⟨g,group,diff,r,row,s,lit⟩)
      · exact ⟨r,Or.inl home,s,lit⟩
      · exact ⟨r,Or.inr ⟨g,⟨group,diff⟩,row⟩,s,lit⟩
  simp only [boundary,GuardPrivate.shared,List.mem_filter,List.contains_iff_mem,CNF.mem_distinctVars,outsideVars]

def Public (p : Network) (v : Nat) : Prop :=
  v ∈ p.1.vars ∨ ∃ f ∈ p.2, ∃ g ∈ p.2, g ≠ f ∧ v ∈ f.vars ∧ v ∈ g.vars

def formula (p : Network) : CNF Nat := p.1 ++ p.2.flatten

theorem glue {p : Network} (a : Nat → Bool) :
    p.1.eval a = true ∧ (∀ f ∈ p.2, Projects f (boundary p f) a) ↔
    ∃ b, (formula p).eval b = true ∧ ∀ v, Public p v → b v = a v := by
  classical
  constructor
  · rintro ⟨core,models⟩
    let w (f : CNF Nat) : Nat → Bool := if h : f ∈ p.2 then Classical.choose (models f h) else a
    have ready (f : CNF Nat) (h : f ∈ p.2) :
        f.eval (w f) = true ∧ Agree (boundary p f) (w f) a := by
      simpa only [w,dite_eq_left h] using Classical.choose_spec (models f h)
    let Own (v : Nat) := ∃ f ∈ p.2, v ∈ f.vars
    let b (v : Nat) := if Public p v then a v else
      if h : Own v then w (Classical.choose h) v else a v
    have keep (v : Nat) (exposed : Public p v) : b v = a v := ite_eq_left exposed
    have localAgreement (f : CNF Nat) (seen : f ∈ p.2) (v : Nat) (used : v ∈ f.vars) : b v = w f v := by
      by_cases exposed : Public p v
      · rw [keep v exposed]
        apply ((ready f seen).2 v ?_).symm
        apply boundary_mem.mpr
        refine ⟨used,?_⟩
        rcases exposed with base | ⟨g,hg,j,hj,diff,vg,vj⟩
        · exact Or.inl base
        · by_cases same : g = f
          · exact Or.inr ⟨j,hj,by simpa only [same] using diff,vj⟩
          · exact Or.inr ⟨g,hg,same,vg⟩
      · have owner : Own v := ⟨f,seen,used⟩
        have chosen := Classical.choose_spec owner
        have same : Classical.choose owner = f := by
          by_contra sep
          exact exposed (Or.inr ⟨f,seen,_,chosen.1,sep,used,chosen.2⟩)
        simp only [b,ite_eq_right exposed,dite_eq_left owner,same]
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,keep⟩
    intro r used
    rcases List.mem_append.mp used with base | grouped
    · have sat := (CNF.eval_eq_true_iff ..).mp core r base
      rw [← Clause.eval_congr (fun l h => keep l.1 (Or.inl (CNF.mem_vars.mpr ⟨r,base,l.2,h⟩)))] at sat
      exact sat
    · obtain ⟨f,seen,row⟩ := List.mem_flatten.mp grouped
      have sat := (CNF.eval_eq_true_iff ..).mp (ready f seen).1 r row
      rw [← Clause.eval_congr (fun l h => localAgreement f seen l.1 (CNF.mem_vars.mpr ⟨r,row,l.2,h⟩))] at sat
      exact sat
  · rintro ⟨b,sat,keep⟩
    have base := sat
    simp only [formula,CNF.eval_append,Bool.and_eq_true] at base
    refine ⟨(CNF.eval_congr fun v h => keep v (Or.inl h)).symm.trans base.1,?_⟩
    intro f seen
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r row
      exact (CNF.eval_eq_true_iff ..).mp sat r (List.mem_append_right _ (List.mem_flatten.mpr ⟨f,seen,row⟩))
    · intro v interface
      obtain ⟨here,base | ⟨g,hg,diff,there⟩⟩ := boundary_mem.mp interface
      · exact keep v (Or.inl base)
      · exact keep v (Or.inr ⟨f,seen,g,hg,diff,here,there⟩)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Distributed
