import ResidualUnitBankAdaptiveSharedGateMajorityPocketNative
import ResidualBinaryFramePolynomialNative

/-! Use the failed majority clauses to locate the names that may change.
Solve the remaining obligations exactly when this restriction is binary. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows)
open OneTerminalBatch (Free)
open MajorityPocket (pocket Trial Query)

set_option maxHeartbeats 650000

abbrev Problem := CNF Nat × Names
abbrev Plan := CNF Nat × Names × Names

def project (area : Names) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => area.contains l.1

def misses (rows : CNF Nat) (votes : Names) : CNF Nat :=
  rows.filter fun c => !c.eval votes.contains

def prepare (f : CNF Nat) (area : Names) : Plan :=
  let rows := localRows f area
  let body := rows.map (project area)
  let votes := MajorityPocket.majority rows
  (body,votes,(misses body votes).distinctVars)

def fixedTrue (votes editable : Names) (l : Literal Nat) : Bool :=
  !editable.contains l.1 && (votes.contains l.1 == l.2)

def trim (s : Plan) : CNF Nat :=
  (s.1.filter fun r => !(r.any (fixedTrue s.2.1 s.2.2))).map (project s.2.2)

def compose (votes editable : Names) (a : Nat → Bool) (x : Nat) : Bool :=
  if editable.contains x then a x else votes.contains x

theorem projected_eval {r : Clause Nat} {area votes : Names} :
    (project area r).eval votes.contains = MajorityPocket.covers area votes r := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,MajorityPocket.covers,List.any_eq_true]
  constructor
  · rintro ⟨l,hl,good⟩
    obtain ⟨hr,hm⟩ := List.mem_filter.mp hl
    exact ⟨l,hr,Bool.and_eq_true_iff.mpr ⟨hm,beq_iff_eq.mpr good⟩⟩
  · rintro ⟨l,hl,good⟩
    obtain ⟨member,sign⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨l,List.mem_filter.mpr ⟨hl,member⟩,beq_iff_eq.mp sign⟩

theorem trim_exact (s : Plan) (a : Nat → Bool) :
    (trim s).eval a = true ↔ s.1.eval (compose s.2.1 s.2.2 a) = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro good r listed
    by_cases yes : r.any (fixedTrue s.2.1 s.2.2) = true
    · obtain ⟨l,hl,correct⟩ := List.any_eq_true.mp yes
      obtain ⟨frozen,bit⟩ := Bool.and_eq_true_iff.mp correct
      have frozen' : s.2.2.contains l.1 = false := Bool.eq_false_iff.mpr fun hit => by
        rw [hit] at frozen
        contradiction
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by
        change compose s.2.1 s.2.2 a l.1 = l.2
        simp only [compose,frozen',Bool.false_eq_true,ite_false]
        exact beq_iff_eq.mp bit⟩
    · have remain : project s.2.2 r ∈ trim s :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,by simp [yes]⟩)
      obtain ⟨l,hl,correct⟩ := (Clause.eval_eq_true_iff ..).mp (good _ remain)
      obtain ⟨inRow,canChange⟩ := List.mem_filter.mp hl
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,by
        change compose s.2.1 s.2.2 a l.1 = l.2
        simp only [compose,canChange,ite_true]
        exact correct⟩
  · intro good r listed
    obtain ⟨source,member,rfl⟩ := List.mem_map.mp listed
    obtain ⟨earlier,noTrue⟩ := List.mem_filter.mp member
    obtain ⟨l,hl,correct⟩ := (Clause.eval_eq_true_iff ..).mp (good _ earlier)
    have used : s.2.2.contains l.1 = true := by
      by_contra off
      change compose s.2.1 s.2.2 a l.1 = l.2 at correct
      have frozen := Bool.eq_false_iff.mpr off
      simp only [compose,frozen,Bool.false_eq_true,ite_false] at correct
      have existsTrue : source.any (fixedTrue s.2.1 s.2.2) = true :=
        List.any_eq_true.mpr ⟨l,hl,by rw [fixedTrue,frozen,correct]; simp⟩
      simp [existsTrue] at noTrue
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,used⟩,by
      change compose s.2.1 s.2.2 a l.1 = l.2 at correct
      simpa only [compose,used,ite_true] using correct⟩

theorem trim_sat_exact (s : Plan) : (trim s).Satisfiable ↔
    ∃ a : Nat → Bool,(∀ v ∉ s.2.2,a v = s.2.1.contains v) ∧ s.1.eval a = true := by
  constructor
  · rintro ⟨a,works⟩
    exact ⟨compose s.2.1 s.2.2 a,fun v off => by simp [compose,off],(trim_exact s a).mp works⟩
  · rintro ⟨a,stable,works⟩
    refine ⟨a,(trim_exact s a).mpr ?_⟩
    have same : compose s.2.1 s.2.2 a = a := by
      funext v
      by_cases within : v ∈ s.2.2
      · simp [compose,within]
      · simp [compose,within,stable v within]
    rwa [same]

def check (f : CNF Nat) (area : Names) : Bool :=
  let rest := trim (prepare f area)
  if BinaryCells.binary rest then TwoSAT.solve rest else false

theorem check_exact (f : CNF Nat) (area : Names) : check f area = true ↔
    (∀ c ∈ trim (prepare f area),c.length ≤ 2) ∧
      ∃ a : Nat → Bool,(∀ v ∉ (prepare f area).2.2,a v = (prepare f area).2.1.contains v) ∧
        (prepare f area).1.eval a = true := by
  let rest := trim (prepare f area)
  have form : check f area = (BinaryCells.binary rest && TwoSAT.solve rest) := by
    change (if BinaryCells.binary rest then TwoSAT.solve rest else false) = _
    cases BinaryCells.binary rest <;> rfl
  rw [form,Bool.and_eq_true,BinaryCells.binary_iff,TwoSAT.solve_eq_true_iff,trim_sat_exact]
  exact ⟨fun ⟨small,_,model⟩ => ⟨small,model⟩,fun ⟨small,model⟩ => ⟨small,small,model⟩⟩

theorem keeps_majority {f : CNF Nat} {area : Names} (accepted : MajorityPocket.certify f area = true) :
    check f area = true := by
  let rows := localRows f area
  let votes := MajorityPocket.majority rows
  let body : CNF Nat := rows.map (project area)
  have all : body.eval votes.contains = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    rw [projected_eval]
    exact List.all_eq_true.mp accepted c hc
  have noMiss : misses body votes = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    have yes := (CNF.eval_eq_true_iff ..).mp all c hc
    simp [yes]
  have empty : trim (prepare f area) = [] := by
    change trim (body,votes,(misses body votes).distinctVars) = _
    rw [noMiss]
    have rejects : (body.filter fun r => !(r.any (fixedTrue votes []))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp all r hr)
      have someTrue : r.any (fixedTrue votes []) = true := List.any_eq_true.mpr
        ⟨l,hl,Bool.and_eq_true_iff.mpr ⟨rfl,beq_iff_eq.mpr bit⟩⟩
      simp [someTrue]
    change (body.filter fun r => !(r.any (fixedTrue votes []))).map (project []) = []
    rw [rejects]
    rfl
  change (if BinaryCells.binary (trim (prepare f area)) then TwoSAT.solve (trim (prepare f area)) else false) = true
  rw [empty]
  decide +kernel

def witness (f : CNF Nat) (area : Names) : Names :=
  let s := prepare f area
  let model := BinaryFrameMonomials.center (trim s)
  area.filter (compose s.2.1 s.2.2 model.contains)

theorem witness_certified {f : CNF Nat} {area : Names} (yes : check f area = true) :
    (localRows f area).all (MajorityPocket.covers area (witness f area)) = true := by
  let s := prepare f area
  obtain ⟨width,stable⟩ := (check_exact f area).mp yes
  have possible := (trim_sat_exact s).mpr stable
  let a := (BinaryFrameMonomials.center (trim s)).contains
  have works : (trim s).eval a = true := by
    change (trim s).eval ((BinaryFrameMonomials.center (trim s)).contains) = true
    rw [BinaryFrameMonomials.center_reads]
    exact TwoSAT.eval_assignment_of_satisfiable width possible
  have body := (trim_exact s a).mp works
  apply List.all_eq_true.mpr
  intro c hc
  have sat := (CNF.eval_eq_true_iff ..).mp body (project area c) (List.mem_map_of_mem hc)
  obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp sat
  obtain ⟨atC,atArea⟩ := List.mem_filter.mp hl
  have bit : (witness f area).contains l.1 = l.2 := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem]
    change l.1 ∈ area.filter (compose s.2.1 s.2.2 a) ↔ l.2 = true
    rw [List.mem_filter]
    change compose s.2.1 s.2.2 a l.1 = l.2 at ok
    simp [List.contains_iff_mem.mp atArea,ok]
  exact List.any_eq_true.mpr ⟨l,atC,Bool.and_eq_true_iff.mpr ⟨atArea,beq_iff_eq.mpr bit⟩⟩

theorem check_free {f : CNF Nat} {area : Names} (checked : check f area = true) : Free f area := by
  let votes := witness f area
  intro a
  let b (v : Nat) := if area.contains v then votes.contains v else a v
  refine ⟨b,fun v off => by simp [b,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp (witness_certified checked) c hc)
  obtain ⟨inside,sign⟩ := Bool.and_eq_true_iff.mp yes
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
  change (if area.contains l.1 = true then votes.contains l.1 else a l.1) = l.2
  rw [ite_eq_left inside]
  exact beq_iff_eq.mp sign

def offer (q : Query) (seed : Nat) : List Names :=
  let s := pocket (q,seed)
  if check q.1 s then [s] else []

def atPort (q : Query) : List Names := q.1.distinctVars.flatMap (offer q)
def areas (f : CNF Nat) : List Names := f.distinctVars.flatMap (fun root => atPort (f,root))
def contract (f : CNF Nat) : CNF Nat := outsideRows f (areas f).flatten

theorem area_free {f : CNF Nat} {s : Names} (used : s ∈ areas f) : Free f s := by
  obtain ⟨v,_,listed⟩ := List.mem_flatMap.mp used
  obtain ⟨w,_,seen⟩ := List.mem_flatMap.mp listed
  by_cases ok : check f (pocket ((f,v),w)) = true
  · have same : s = pocket ((f,v),w) := by simpa [offer,ok] using seen
    exact same ▸ check_free ok
  · simp [offer,ok] at seen

theorem pocket_listed {f : CNF Nat} {root seed : Nat} (rootLive : root ∈ f.distinctVars)
    (seedLive : seed ∈ f.distinctVars) (yes : check f (pocket ((f,root),seed)) = true) :
    pocket ((f,root),seed) ∈ areas f := by
  refine List.mem_flatMap.mpr ⟨root,rootLive,List.mem_flatMap.mpr ⟨seed,seedLive,?_⟩⟩
  simp [offer,yes]

theorem retains_areas (f : CNF Nat) : MajorityPocket.areas f ⊆ areas f := by
  intro s used
  obtain ⟨r,rootLive,rs⟩ := List.mem_flatMap.mp used
  obtain ⟨w,seedLive,old⟩ := List.mem_flatMap.mp rs
  by_cases allowed : MajorityPocket.certify f (pocket ((f,r),w)) = true
  · have same : s = pocket ((f,r),w) := by simpa [MajorityPocket.offer,allowed] using old
    exact same ▸ pocket_listed rootLive seedLive (keeps_majority allowed)
  · simp [MajorityPocket.offer,allowed] at old

theorem contract_exact (f : CNF Nat) (a : Nat → Bool) :
    (contract f).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ (areas f).flatten,b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ => area_free) a

theorem contract_sat (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,_,works⟩ := (contract_exact f a).mp ok
    exact ⟨b,works⟩
  · rintro ⟨a,ok⟩
    exact ⟨a,(contract_exact f a).mpr ⟨a,fun _ _ => rfl,ok⟩⟩

def run (f : CNF Nat) : Option Bool := (RelaxationClosure.run (contract f)).orElse (fun _ => MajorityPocket.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ a => (RelaxationClosure.run_exact a).trans (contract_sat f))
    (fun _ a => MajorityPocket.run_exact a) hit

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair
