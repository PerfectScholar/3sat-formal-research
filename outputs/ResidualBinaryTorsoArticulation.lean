import ResidualBinaryTorsoPathCycleActual
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorNative

/-! Project each incidence component with the same excluded name onto its
two possible boundary values. The component discovery is independent of signs
assigned at the boundary. -/
namespace CanonicalResidual.BinaryTorsoPath.Articulation

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows mem_local)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence.Components
  (discover discover_mem catalogue_closed catalogue_ready seed_hit seed_catalogued atSeed)
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either either_true either_false either_poly)

abbrev Query := CNF Nat × Nat
abbrev Profile := Option Bool × Option Bool
abbrev Reports := CNF Nat × List Profile

def query (q : Query) : Trim.Query := (q.1,q.1.distinctVars.filter fun v => v != q.2)

def regions (q : Query) : List Names := discover (query q)

def arms (q : Query) : List (CNF Nat) := (regions q).map (localRows q.1)

def guard (q : Query) : CNF Nat := q.1.filter fun r => r.all fun l => l.1 == q.2

def admits (q : Query) (b : Bool) : Prop := ∃ a : Nat → Bool,q.1.eval a = true ∧ a q.2 = b

def withValue (q : Query) (b : Bool) : CNF Nat := [(q.2,b)] :: q.1

def localProfile (q : Query) : Profile :=
  (Cycle.MixedCover.solve (withValue q false),Cycle.MixedCover.solve (withValue q true))

def prepare (q : Query) : Reports :=
  (guard q,(arms q).map fun f => localProfile (f,q.2))

def valueAt (b : Bool) (p : Profile) : Option Bool := if b then p.2 else p.1

def checkBit (b : Bool) (r : Reports) : Option Bool :=
  if r.1.eval (fun _ => b) then meet (r.2.map (valueAt b)) else some false

def finish (r : Reports) : Profile := (checkBit false r,checkBit true r)

def inspect (q : Query) : Profile := finish (prepare q)

def tryPort (q : Query) : Option Bool :=
  let p := inspect q
  either [p.1,p.2]

def attempt (f : CNF Nat) : Option Bool := f.distinctVars.findSome? fun v => tryPort (f,v)

def CoveredAt (q : Query) : Prop :=
  ∀ f ∈ arms q, ∀ b, Cycle.MixedCover.Coverage (withValue (f,q.2) b)

def HasPort (f : CNF Nat) : Prop := ∃ v ∈ f.distinctVars,CoveredAt (f,v)

theorem active_iff (q : Query) (v : Nat) :
    v ∈ Blocks.active (query q) ↔ v ∈ q.1.distinctVars ∧ v ≠ q.2 := by
  simp [Blocks.active,query]

theorem regions_cover {q : Query} {v : Nat} (used : v ∈ q.1.distinctVars) (off : v ≠ q.2) :
    ∃ s ∈ regions q,v ∈ s := by
  have h := (active_iff q v).mpr ⟨used,off⟩
  exact ⟨atSeed (query q) v,discover_mem.mpr (seed_catalogued h),seed_hit h⟩

theorem region_excludes {q : Query} {s : Names} (used : s ∈ regions q) : q.2 ∉ s := by
  intro seen
  have hit := Blocks.block_scope (discover_mem.mp used) seen
  exact ((active_iff q q.2).mp hit).2 rfl

theorem regions_agree {q : Query} {s t : Names} (hs : s ∈ regions q) (ht : t ∈ regions q) {v : Nat}
    (hv : v ∈ s) (hw : v ∈ t) : s = t :=
  Blocks.overlap_equal (catalogue_ready (query q)) (discover_mem.mp hs) (discover_mem.mp ht) hv hw

theorem region_closed {q : Query} {s : Names} (hs : s ∈ regions q) {r : Clause Nat}
    (hr : r ∈ localRows q.1 s) {l : Literal Nat} (hl : l ∈ r) (off : l.1 ≠ q.2) : l.1 ∈ s := by
  have live : l.1 ∈ q.1.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,l.2,hl⟩)
  exact catalogue_closed (discover_mem.mp hs) r hr l hl
    (Blocks.mem_active.mp ((active_iff q l.1).mpr ⟨live,off⟩)).2

theorem mem_guard {q : Query} {r : Clause Nat} :
    r ∈ guard q ↔ r ∈ q.1 ∧ ∀ l ∈ r,l.1 = q.2 := by
  simp [guard,List.all_eq_true]

theorem admits_iff_arms (q : Query) (b : Bool) :
    admits q b ↔ (guard q).eval (fun _ => b) = true ∧ ∀ f ∈ arms q,admits (f,q.2) b := by
  constructor
  · rintro ⟨a,model,pin⟩
    have evals := (CNF.eval_eq_true_iff ..).mp model
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r hr
      obtain ⟨fromF,onlyPin⟩ := mem_guard.mp hr
      obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp (evals r fromF)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [onlyPin l hl,pin] using good⟩
    · intro f hf
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
      exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => evals r (mem_local.mp hr).1),pin⟩
  · rintro ⟨portWorks,each⟩
    classical
    have someModel (s : Names) (hs : s ∈ regions q) :
        admits (localRows q.1 s,q.2) b := each _ (List.mem_map_of_mem hs)
    let localModel (s : Names) (hs : s ∈ regions q) := (someModel s hs).choose
    let located (v : Nat) := ∃ s ∈ regions q,v ∈ s
    let stitched (v : Nat) : Bool :=
      if h : located v then localModel h.choose h.choose_spec.1 v else b
    have atPin : stitched q.2 = b := by
      have outside : ¬ located q.2 := fun ⟨s,hs,used⟩ => region_excludes hs used
      simp [stitched,outside]
    have agree {s : Names} (hs : s ∈ regions q) {v : Nat} (use : v ∈ s) :
        stitched v = localModel s hs v := by
      have found : located v := ⟨s,hs,use⟩
      have eq : found.choose = s := regions_agree found.choose_spec.1 hs found.choose_spec.2 use
      change (if h : located v then localModel h.choose h.choose_spec.1 v else b) = _
      rw [dite_eq_left found]
      simp only [eq]
    refine ⟨stitched,(CNF.eval_eq_true_iff ..).mpr ?_,atPin⟩
    intro r hr
    by_cases entirely : ∀ l ∈ r,l.1 = q.2
    · have hit := (CNF.eval_eq_true_iff ..).mp portWorks r (mem_guard.mpr ⟨hr,entirely⟩)
      obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp hit
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [entirely l hl,atPin] using good⟩
    · push Not at entirely
      obtain ⟨l,hl,off⟩ := entirely
      have used := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
      obtain ⟨s,hs,hsLit⟩ := regions_cover used off
      have here := mem_local.mpr ⟨hr,l,hl,hsLit⟩
      have localWorks : (localRows q.1 s).eval (localModel s hs) = true :=
        (someModel s hs).choose_spec.1
      have correctPort : localModel s hs q.2 = b := (someModel s hs).choose_spec.2
      obtain ⟨w,hw,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp localWorks r here)
      have same : stitched w.1 = localModel s hs w.1 := by
        by_cases on : w.1 = q.2
        · simpa only [on,atPin] using correctPort.symm
        · exact agree hs (region_closed hs here hw on)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨w,hw,same.trans good⟩

theorem withValue_exact (q : Query) (b : Bool) :
    (withValue q b).Satisfiable ↔ admits q b := by
  constructor
  · rintro ⟨a,ok⟩
    have r := (CNF.eval_eq_true_iff ..).mp ok
    have eq := (Clause.eval_eq_true_iff ..).mp (r [(q.2,b)] List.mem_cons_self)
    obtain ⟨l,hl,good⟩ := eq
    obtain rfl := List.mem_singleton.mp hl
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp ok r
      (List.mem_cons_of_mem _ hr)),good⟩
  · rintro ⟨a,ok,h⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | ht
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(q.2,b),List.mem_cons_self,h⟩
    · exact (CNF.eval_eq_true_iff ..).mp ok r ht

theorem localProfile_exact {q : Query} {b a : Bool} (out : valueAt b (localProfile q) = some a) :
    a = true ↔ admits q b := by
  have needed : Cycle.MixedCover.solve (withValue q b) = some a := by cases b <;> exact out
  exact (Cycle.MixedCover.solve_exact needed).trans (withValue_exact q b)

private theorem meet_true_iff (as : List (Option Bool)) :
    meet as = some true ↔ ∀ a ∈ as,a = some true := by
  by_cases all : ∀ a ∈ as,a = some true
  · have good := List.all_eq_true.mpr (fun a ha => beq_iff_eq.mpr (all a ha))
    have no : as.contains (some false) ≠ true := fun h => by
      have wrong := all _ (List.contains_iff_mem.mp h)
      contradiction
    rw [meet,ite_eq_right no,ite_eq_left good]
    exact ⟨fun _ => all,fun _ => rfl⟩
  · have notAll : as.all (· == some true) ≠ true := fun h =>
      all (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp h a ha))
    by_cases no : as.contains (some false) = true
    · rw [meet,ite_eq_left no]
      constructor
      · intro wrong
        cases wrong
      · exact fun h => (all h).elim
    · rw [meet,ite_eq_right no,ite_eq_right notAll]
      constructor
      · intro wrong
        cases wrong
      · exact fun h => (all h).elim

private theorem meet_false_iff (as : List (Option Bool)) :
    meet as = some false ↔ some false ∈ as := by
  by_cases no : some false ∈ as
  · simp [meet,no]
  · by_cases all : as.all (· == some true) = true <;> simp [meet,no,all]

theorem inspect_true_iff (q : Query) (b : Bool) :
    valueAt b (inspect q) = some true ↔ (guard q).eval (fun _ => b) = true ∧
      ∀ f ∈ arms q,valueAt b (localProfile (f,q.2)) = some true := by
  have eq : valueAt b (inspect q) = checkBit b (prepare q) := by cases b <;> rfl
  rw [eq]
  by_cases g : (guard q).eval (fun _ => b) = true
  · simp [checkBit,prepare,g,meet_true_iff,List.map_map,Function.comp_def]
  · simp [checkBit,prepare,g]

theorem inspect_false_iff (q : Query) (b : Bool) :
    valueAt b (inspect q) = some false ↔ (guard q).eval (fun _ => b) ≠ true ∨
      ∃ f ∈ arms q,valueAt b (localProfile (f,q.2)) = some false := by
  have eq : valueAt b (inspect q) = checkBit b (prepare q) := by cases b <;> rfl
  rw [eq]
  by_cases g : (guard q).eval (fun _ => b) = true
  · simp only [checkBit,prepare,g,ite_true,meet_false_iff,
      List.map_map,List.mem_map,Function.comp_def]
    exact ⟨Or.inr,fun h => h.resolve_left (fun impossible => impossible rfl)⟩
  · simp [checkBit,prepare,g]

theorem inspect_exact {q : Query} {b a : Bool} (out : valueAt b (inspect q) = some a) :
    a = true ↔ admits q b := by
  rw [admits_iff_arms]
  cases a with
  | false =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨guardOK,all⟩
      rcases (inspect_false_iff q b).mp out with no | ⟨f,hf,closed⟩
      · exact (no guardOK).elim
      · exact Bool.noConfusion ((localProfile_exact closed).mpr (all f hf))
  | true =>
    refine ⟨fun _ => ?_,fun _ => rfl⟩
    obtain ⟨guardOK,all⟩ := (inspect_true_iff q b).mp out
    exact ⟨guardOK,fun f hf => (localProfile_exact (all f hf)).mp rfl⟩

theorem tryPort_exact {q : Query} {a : Bool} (out : tryPort q = some a) :
    a = true ↔ q.1.Satisfiable := by
  have sat : q.1.Satisfiable ↔ admits q false ∨ admits q true := by
    constructor
    · rintro ⟨a,ma⟩
      cases h : a q.2
      · exact .inl ⟨a,ma,h⟩
      · exact .inr ⟨a,ma,h⟩
    · rintro (⟨a,ma,_⟩ | ⟨a,ma,_⟩) <;> exact ⟨a,ma⟩
  rw [sat]
  change either [valueAt false (inspect q),valueAt true (inspect q)] = some a at out
  cases a with
  | false =>
    constructor
    · intro impossible
      cases impossible
    · rintro (model | model)
      · have h := (either_false _).mp out _ List.mem_cons_self
        exact Bool.noConfusion ((inspect_exact h).mpr model)
      · have h := (either_false _).mp out _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact Bool.noConfusion ((inspect_exact h).mpr model)
  | true =>
    refine ⟨fun _ => ?_,fun _ => rfl⟩
    have h := (either_true _).mp out
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with l | r
    · exact .inl ((inspect_exact l.symm).mp rfl)
    · exact .inr ((inspect_exact r.symm).mp rfl)

theorem attempt_exact {f : CNF Nat} {a : Bool} (out : attempt f = some a) :
    a = true ↔ f.Satisfiable := by
  obtain ⟨v,_,h⟩ := List.exists_of_findSome?_eq_some out
  exact tryPort_exact h

theorem attempt_of_tryPort {f : CNF Nat} {v : Nat} {b : Bool}
    (used : v ∈ f.distinctVars) (hit : tryPort (f,v) = some b) : attempt f = some b := by
  cases h : attempt f with
  | some c =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((attempt_exact h).trans (tryPort_exact hit).symm))
  | none =>
    rw [List.findSome?_eq_none_iff.mp h _ used] at hit
    contradiction

theorem inspect_total {q : Query} (width : ∀ r ∈ q.1,r.length ≤ 3) (cover : CoveredAt q)
    (b : Bool) : ∃ a,valueAt b (inspect q) = some a := by
  by_cases g : (guard q).eval (fun _ => b) = true
  · by_cases denial : ∃ f ∈ arms q,valueAt b (localProfile (f,q.2)) = some false
    · exact ⟨false,(inspect_false_iff q b).mpr (.inr denial)⟩
    · refine ⟨true,(inspect_true_iff q b).mpr ⟨g,?_⟩⟩
      intro f hf
      have localWidth : ∀ r ∈ withValue (f,q.2) b,r.length ≤ 3 := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
          exact width r (mem_local.mp h).1
      obtain ⟨a,t⟩ := Cycle.MixedCover.solve_total localWidth (cover f hf b)
      have answer : valueAt b (localProfile (f,q.2)) = some a := by cases b <;> exact t
      cases a
      · exact (denial ⟨f,hf,answer⟩).elim
      · exact answer
  · exact ⟨false,(inspect_false_iff q b).mpr (.inl g)⟩

theorem tryPort_total {q : Query} (width : ∀ r ∈ q.1,r.length ≤ 3) (cover : CoveredAt q) :
    ∃ a,tryPort q = some a := by
  obtain ⟨a,h⟩ := inspect_total width cover false
  obtain ⟨b,k⟩ := inspect_total width cover true
  have hh : (inspect q).1 = some a := h
  have kk : (inspect q).2 = some b := k
  cases a <;> cases b <;> simp [tryPort,hh,kk,either]

theorem attempt_total {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (cover : HasPort f) :
    ∃ a,attempt f = some a := by
  obtain ⟨v,used,all⟩ := cover
  obtain ⟨b,done⟩ := tryPort_total width all
  exact ⟨b,attempt_of_tryPort used done⟩

private def shareZero (v : Nat) : Nat := if v == 0 then 0 else 100+v

def joinedRings : CNF Nat := Cycle.naeRing 5 ++ (Cycle.naeRing 6).relabel shareZero

def threeArms : CNF Nat :=
  [[(0,true),(11,true),(12,true)],[(0,false),(21,true),(22,true)],[(0,true),(31,true),(32,true)]]

#eval [joinedRings,threeArms].map fun f =>
  (Cycle.MixedCover.solve f,(regions (f,0)).length,inspect (f,0))

end CanonicalResidual.BinaryTorsoPath.Articulation
