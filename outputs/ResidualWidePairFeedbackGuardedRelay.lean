import ResidualWidePairFeedbackBinaryChainsReplay
import ResidualProbeTrace

/-! One extra ternary gate prevents an already learned path from short-circuiting
the endpoint at the binary precheck. The proof allows all original candidates. -/
namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.GuardedRelay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width check_model)
open TwoClauseConsequences (candidates_exact denial)
open CachedDenials (viable keys key)
open TwoWideBinaryClosure.Cached (Lit)
open ConditionalCapacity.Feedback.Replay (input first)
open ConditionalCapacity.Feedback.BinaryChains.Replay (bridge)

set_option maxHeartbeats 1850000
set_option maxRecDepth 18000

def gate : Clause Nat := [(12,true),(27,true),(26,false)]
def target : Clause Nat := [(12,true),(27,true)]
def wrapped : CNF Nat := input ++ [gate]
def sample : CNF Nat := [first,bridge,target]

private def witness (x : Nat) : Bool := [0,5,7,10,13,14,17,21,25,26].contains x

private theorem witness_original : input.eval witness = true := by decide +kernel
private theorem model_y : wrapped.eval (Function.update witness 12 true) = true := by decide +kernel
private theorem model_u : wrapped.eval (Function.update witness 27 true) = true := by decide +kernel

theorem wrapped_sat : wrapped.Satisfiable := ⟨_,model_y⟩

theorem wrapped_width : ∀ r ∈ wrapped,r.length ≤ 3 := by
  have sizes : wrapped.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact fun r used => of_decide_eq_true (List.all_eq_true.mp sizes r used)

private theorem seen_y : 12 ∈ wrapped.vars := CNF.mem_vars.mpr
  ⟨gate,List.mem_append_right _ (by simp),true,by decide⟩

private theorem seen_u : 27 ∈ wrapped.vars := CNF.mem_vars.mpr
  ⟨gate,List.mem_append_right _ (by simp),true,by decide⟩

private theorem old_vars {v : Nat} (found : v ∈ input.vars) : v ∈ wrapped.vars := by
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp found
  exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,b,seen⟩

private theorem seen_z : 13 ∈ wrapped.vars :=
  old_vars (CNF.mem_vars.mpr ⟨[(13,true),(7,false),(10,false)],List.mem_append_left _
    (by decide +kernel),true,by decide⟩)

private theorem seen_h : 26 ∈ wrapped.vars := CNF.mem_vars.mpr
  ⟨gate,List.mem_append_right _ (by simp),false,by decide⟩

attribute [local irreducible] wrapped atRound

theorem sample_keys : sample ⊆ keys wrapped := by
  have insert (r : Clause Nat) (same : key r = r) (size : r.length ≤ 2) (scope : ∀ l ∈ r,l.1 ∈ wrapped.vars) :
      r ∈ keys wrapped :=
    same ▸ List.mem_dedup.mpr (List.mem_map_of_mem (candidates_exact.mpr ⟨size,scope⟩))
  intro r used
  simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · refine insert first (by decide) (by decide) fun l hl => ?_
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact seen_y
    · exact seen_z
  · refine insert bridge (by decide) (by decide) fun l hl => ?_
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact seen_z
    · exact seen_h
  · refine insert target (by decide) (by decide) fun l hl => ?_
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact seen_y
    · exact seen_u

theorem project_first :
    atRound (wrapped,sample) 1 = sample.filter ((atRound (prepare wrapped) 1).contains) :=
  round_one_project (f := wrapped) (small := sample) (large := keys wrapped) sample_keys

private theorem shape {f : CNF Nat} {r : Clause Nat} (offered : r ∈ keys f) :
    r.length ≤ 2 ∧ ∀ l m : Lit,r = [l,m] → l.1 < m.1 := by
  obtain ⟨raw,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp offered)
  have size := (candidates_exact.mp used).1
  rcases raw with _ | ⟨l,_ | ⟨m,_ | ⟨v,rest⟩⟩⟩
  · simp [key]
  · simp [key]
  · by_cases equal : l.1 = m.1
    · simp [key,equal]
    · by_cases sorted : l.1 < m.1
      · refine ⟨by simp [key,equal,sorted],fun a b same => ?_⟩
        have ⟨rfl,rfl⟩ : l = a ∧ m = b := by simpa [key,equal,sorted] using same
        exact sorted
      · refine ⟨by simp [key,equal,sorted],fun a b same => ?_⟩
        have ⟨rfl,rfl⟩ : m = a ∧ l = b := by simpa [key,equal,sorted] using same
        omega
  · simp at size

private theorem only_flip {a : Nat → Bool} {v : Nat} {l : Lit}
    (bad : a l.1 ≠ l.2) (good : Function.update a v true l.1 = l.2) : l = (v,true) := by
  obtain ⟨name,s⟩ := l
  by_cases equal : name = v
  · subst name
    cases s <;> simp_all
  · exact (bad (by simpa [Function.update_of_ne equal] using good)).elim

/-- If a sorted short clause is true on both single-coordinate flips but false
on the common assignment, it consists exactly of those two positive names. -/
theorem only_binary_target {a : Nat → Bool} {y u : Nat} (order : y < u) {r : Clause Nat}
    (short : r.length ≤ 2) (sorted : ∀ l m : Lit,r = [l,m] → l.1 < m.1)
    (holdsY : r.eval (Function.update a y true) = true)
    (holdsU : r.eval (Function.update a u true) = true)
    (bad : r.eval a = false) : r = [(y,true),(u,true)] := by
  have off {l : Lit} (member : l ∈ r) : a l.1 ≠ l.2 := fun live =>
    Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,member,live⟩))
  obtain ⟨l,inL,yesL⟩ := (Clause.eval_eq_true_iff ..).mp holdsY
  obtain ⟨m,inM,yesM⟩ := (Clause.eval_eq_true_iff ..).mp holdsU
  have listedY : (y,true) ∈ r := only_flip (off inL) yesL ▸ inL
  have listedU : (u,true) ∈ r := only_flip (off inM) yesM ▸ inM
  have apart : ((y,true) : Lit) ≠ (u,true) := fun e => order.ne (congrArg Prod.fst e)
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨v,rest⟩⟩⟩
  · simp at listedY
  · exact (apart ((List.mem_singleton.mp listedY).trans (List.mem_singleton.mp listedU).symm)).elim
  · rcases List.mem_pair.mp listedY with left | left <;> rcases List.mem_pair.mp listedU with right | right
    · exact (apart (left.trans right.symm)).elim
    · rw [← left,← right]
    · have reversed := sorted l m rfl
      rw [← left,← right] at reversed
      exact (Nat.lt_asymm order reversed).elim
    · exact (apart (left.trans right.symm)).elim
  · simp at short

theorem first_projection (seen : atRound (wrapped,sample) 1 = [first,bridge]) :
    first ∈ atRound (prepare wrapped) 1 ∧ bridge ∈ atRound (prepare wrapped) 1 ∧
      target ∉ atRound (prepare wrapped) 1 := by
  have result := project_first.symm.trans seen
  have kept {q : Clause Nat} (hq : q ∈ [first,bridge]) : q ∈ atRound (prepare wrapped) 1 := by
    rw [← result] at hq
    exact List.contains_iff_mem.mp (List.mem_filter.mp hq).2
  refine ⟨kept (by simp),kept (by simp),?_⟩
  intro hit
  have localHit := List.mem_filter.mpr ⟨(by simp [sample] : target ∈ sample),List.contains_iff_mem.mpr hit⟩
  rw [result] at localHit
  exact (by decide : target ∉ [first,bridge]) localHit

theorem target_binary_live (seen : atRound (wrapped,sample) 1 = [first,bridge]) :
    viable (GuardImplicationTable.build (base (augmented (prepare wrapped) (atRound (prepare wrapped) 1))))
      target = true := by
  let ps := prepare wrapped
  let f := augmented ps (atRound ps 1)
  have absent := (first_projection seen).2.2
  have eval_base : (base f).eval witness = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨where_,_⟩ := List.mem_filter.mp used
    change r ∈ wrapped ++ atRound ps 1 at where_
    rcases List.mem_append.mp where_ with raw | learned
    · have source : r ∈ input ++ [gate] := by simpa only [wrapped] using raw
      rcases List.mem_append.mp source with ordinary | outside
      · exact (CNF.eval_eq_true_iff ..).mp witness_original _ ordinary
      · obtain rfl := List.mem_singleton.mp outside
        have impossible : gate.length ≤ 2 := of_decide_eq_true (List.mem_filter.mp used).2
        simp [gate] at impossible
    · have route : r ∈ keys wrapped := (atRound_sublist ps 1).subset learned
      have ⟨short,ascending⟩ := shape route
      have afterY : f.eval (Function.update witness 12 true) = true :=
        (atRound_eval ps 1 _).trans model_y
      have afterU : f.eval (Function.update witness 27 true) = true :=
        (atRound_eval ps 1 _).trans model_u
      have member : r ∈ f := List.mem_append_right _ learned
      have yesY := (CNF.eval_eq_true_iff ..).mp afterY r member
      have yesU := (CNF.eval_eq_true_iff ..).mp afterU r member
      apply Bool.eq_true_of_not_eq_false
      intro bad
      have forced : r = target := only_binary_target (y := 12) (u := 27) (by decide) short ascending yesY yesU bad
      rw [forced] at learned
      exact absent learned
  apply (check_model (base_width f) (denial target)).mpr
  refine ⟨witness,eval_base,?_⟩
  intro l used
  change l ∈ [(12,false),(27,false)] at used
  rcases List.mem_pair.mp used with rfl | rfl <;> rfl

private theorem restricted_width {g : CNF Nat} (small : ∀ r ∈ g,r.length ≤ 2) (units : Clause Nat) :
    ∀ r ∈ g.restrictList units,r.length ≤ 2 := by
  induction units generalizing g with
  | nil => exact small
  | cons l ls ih =>
    rw [CNF.restrictList_cons]
    apply ih
    intro r hr
    obtain ⟨q,hq,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact (List.length_filter_le ..).trans (small q hq)

private theorem restricted_mono {f g : CNF Nat} (sub : f ⊆ g) (units : Clause Nat) :
    f.restrictList units ⊆ g.restrictList units := by
  induction units generalizing f g with
  | nil => exact sub
  | cons l ls ih =>
    rw [CNF.restrictList_cons,CNF.restrictList_cons]
    exact ih (Probe.restrict_mono sub l.1 l.2)

theorem unit_step_keeps_binary_refutation {f : CNF Nat} (bad : ¬ (base f).Satisfiable) :
    refutes (unitPrep f) = true := by
  let pins := sourceUnits f
  let frame := (base f).restrictList pins
  have sub : frame ⊆ unitPrep f :=
    restricted_mono (fun _ h => (List.mem_filter.mp h).1) pins
  have width := restricted_width (base_width f) pins
  have within : frame ⊆ base (unitPrep f) := fun r hr => List.mem_filter.mpr ⟨sub hr,decide_eq_true (width r hr)⟩
  have impossible : ¬ (base (unitPrep f)).Satisfiable := by
    rintro ⟨a,good⟩
    have model : frame.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp good _ (within hr)
    change ((base f).restrictList pins).eval a = true at model
    rw [CNF.eval_restrictList] at model
    exact bad ⟨_,model⟩
  have conflict : (WidePairSupport.prepare (unitPrep f)).1 = true :=
    (GuardImplicationTable.conflict_exact (base_width (unitPrep f))).mpr impossible
  simp [refutes,Capacity.inspect,conflict]

private theorem refuted_after_marks {facts : CNF Nat} (firstIn : first ∈ facts) (bridgeIn : bridge ∈ facts) :
    refutes (residual (wrapped ++ facts) target) = true := by
  let f := wrapped ++ facts
  let g := f.restrictList (denial target)
  have yesFirst : first ∈ f := List.mem_append_right _ firstIn
  have yesBridge : bridge ∈ f := List.mem_append_right _ bridgeIn
  have gateSource : gate ∈ wrapped := by
    rw [wrapped]
    exact List.mem_append_right _ (by simp)
  have yesGate : gate ∈ f := List.mem_append_left _ gateSource
  have posZ0 : [(13,true)] ∈ f.restrict 12 false :=
    CNF.mem_restrict.mpr ⟨first,yesFirst,by decide,rfl⟩
  have posZ : [(13,true)] ∈ g := CNF.mem_restrict.mpr ⟨_,posZ0,by decide,rfl⟩
  have negH0 : [(27,true),(26,false)] ∈ f.restrict 12 false :=
    CNF.mem_restrict.mpr ⟨gate,yesGate,by decide,rfl⟩
  have negH : [(26,false)] ∈ g := CNF.mem_restrict.mpr ⟨_,negH0,by decide,rfl⟩
  have cross0 : bridge ∈ f.restrict 12 false := CNF.mem_restrict.mpr ⟨bridge,yesBridge,by decide,rfl⟩
  have cross : bridge ∈ g := CNF.mem_restrict.mpr ⟨_,cross0,by decide,rfl⟩
  have impossible : ¬ (base g).Satisfiable := by
    rintro ⟨a,model⟩
    have used := (CNF.eval_eq_true_iff ..).mp model
    have pos : [(13,true)] ∈ base g := List.mem_filter.mpr ⟨posZ,rfl⟩
    have neg : [(26,false)] ∈ base g := List.mem_filter.mpr ⟨negH,rfl⟩
    have link : bridge ∈ base g := List.mem_filter.mpr ⟨cross,rfl⟩
    have z : a 13 = true := by simpa [Clause.eval,Literal.eval] using (used _ pos)
    have h : a 26 = false := by simpa [Clause.eval,Literal.eval] using (used _ neg)
    have absurd := used _ link
    simp [bridge,Clause.eval,Literal.eval,z,h] at absurd
  exact unit_step_keeps_binary_refutation impossible

theorem full_second_round (seen : atRound (wrapped,sample) 1 = [first,bridge]) :
    target ∉ atRound (prepare wrapped) 1 ∧ target ∈ atRound (prepare wrapped) 2 := by
  have observed := first_projection seen
  have dead := refuted_after_marks observed.1 observed.2.1
  have offered : target ∈ (prepare wrapped).2 := sample_keys (by simp [sample])
  constructor
  · exact observed.2.2
  · rw [show atRound (prepare wrapped) 2 = step (prepare wrapped) (atRound (prepare wrapped) 1)
      from atRound_succ (prepare wrapped) 1]
    exact step_exact.mpr ⟨offered,.inr ⟨target_binary_live seen,dead⟩⟩

def verify : IO Unit := do
  let scope : Problem := (wrapped,sample)
  let prior := atRound scope 1
  let pending := Capacity.inspect (residual wrapped target)
  let updated := augmented scope prior
  let binaryOpen := viable (GuardImplicationTable.build (base updated)) target
  let observed := step scope prior
  if prior != [first,bridge] || pending != none || !binaryOpen || observed != [first,bridge,target] then
    throw (IO.userError s!"Guarded relay failed: {repr (prior,pending,binaryOpen,observed)}")
  IO.println s!"Guarded relay: {repr prior} then {repr observed}; target initially undecided and still binary-feasible before the second capacity pass"

#eval verify

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.GuardedRelay
