import ResidualBinaryBankTernaryTripleDecision

/-! Cache each conditional binary reduction with its full premise. A pivot
query can delete premises before testing the conditional binary formula. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial

open Cslib.Logic.PL Cslib.Complexity
open BoundedInputResolution (opposite)
open PairProjection (Input outsideRows touches)
open TernaryTriples (remaining graft retained_model graft_model graft_falsifies)

set_option maxHeartbeats 960000
set_option maxRecDepth 12500

abbrev GuardedRow := Clause Nat × Clause Nat
abbrev Entry := Clause Nat × List GuardedRow

def fixedTrue (q r : Clause Nat) : Bool := r.any fun l => q.contains (opposite l)

def reduceRow (q r : Clause Nat) : Option (Clause Nat) :=
  let body := remaining q r
  if fixedTrue q r || !(decide (body.length ≤ 2)) then none else some body

def record (q r : Clause Nat) : Option GuardedRow := (reduceRow q r).map (r,·)

def tagged (f : CNF Nat) (q : Clause Nat) : List GuardedRow := f.filterMap (record q)

def visibleCore (rows : List GuardedRow) (ends : Nat × Nat) : CNF Nat :=
  (rows.filter fun e => !touches ends e.1).map Prod.snd

def directCore (q : Clause Nat) (p : Input) : CNF Nat :=
  (outsideRows p).filterMap (reduceRow q)

def tests (f : CNF Nat) : CNF Nat := BinaryBankHull.catalogue [f]

def cache (f : CNF Nat) : List Entry := (tests f).map fun q => (q,tagged f q)

def denied (ends : Nat × Nat) (query : Entry) : Bool :=
  !TwoSAT.solve (visibleCore query.2 ends)

def frame (entries : List Entry) (ends : Nat × Nat) : CNF Nat :=
  (entries.filter (denied ends)).map Prod.fst

theorem reduceRow_exact {q r v : Clause Nat} :
    reduceRow q r = some v ↔ fixedTrue q r = false ∧ (remaining q r).length ≤ 2 ∧ v = remaining q r := by
  unfold reduceRow
  cases fixedTrue q r <;> by_cases short : (remaining q r).length ≤ 2 <;> simp [short,eq_comm]

theorem fixedTrue_sound {q r : Clause Nat} {a : Nat → Bool} (h : fixedTrue q r = true)
    (no : q.eval a = false) : r.eval a = true := by
  obtain ⟨l,hr,hq⟩ := List.any_eq_true.mp h
  have pin := (Clause.eval_eq_false_iff ..).mp no (opposite l) (List.contains_iff_mem.mp hq)
  change a l.1 = !(!l.2) at pin
  rw [Bool.not_not] at pin
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hr,pin⟩

theorem visibleCore_exact (q : Clause Nat) (p : Input) :
    visibleCore (tagged p.1 q) p.2 = directCore q p := by
  rcases p with ⟨f,ends⟩
  change ((f.filterMap (record q)).filter (fun e => !touches ends e.1)).map Prod.snd =
    (f.filter (fun r => !touches ends r)).filterMap (reduceRow q)
  induction f with
  | nil => rfl
  | cons r tail ih =>
    cases seen : reduceRow q r <;> cases touched : touches ends r <;>
      simp [record,seen,touched,ih]

theorem directCore_width (q : Clause Nat) (p : Input) : ∀ v ∈ directCore q p,v.length ≤ 2 := by
  intro v used
  obtain ⟨r,_,result⟩ := List.mem_filterMap.mp used
  obtain ⟨_,size,rfl⟩ := reduceRow_exact.mp result
  exact size

theorem directCore_model {q : Clause Nat} {p : Input} {a : Nat → Bool}
    (no : q.eval a = false) (outer : (outsideRows p).eval a = true) :
    (directCore q p).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro v used
  obtain ⟨r,hr,result⟩ := List.mem_filterMap.mp used
  obtain ⟨_,_,rfl⟩ := reduceRow_exact.mp result
  exact retained_model no ((CNF.eval_eq_true_iff ..).mp outer r hr)

theorem restore_short {q r : Clause Nat} {p : Input} {a b : Nat → Bool}
    (outside : r ∈ outsideRows p) (short : (remaining q r).length ≤ 2) (no : q.eval a = false)
    (model : (directCore q p).eval b = true) : r.eval (graft q a b) = true := by
  cases past : fixedTrue q r
  · have used : remaining q r ∈ directCore q p :=
      List.mem_filterMap.mpr ⟨r,outside,reduceRow_exact.mpr ⟨past,short,rfl⟩⟩
    exact graft_model no ((CNF.eval_eq_true_iff ..).mp model _ used)
  · exact fixedTrue_sound past (graft_falsifies no b)

theorem visible_refutes_iff (q : Clause Nat) (p : Input) :
    denied p.2 (q,tagged p.1 q) = true ↔ ¬ (directCore q p).Satisfiable := by
  unfold denied
  change (!(TwoSAT.solve (visibleCore (tagged p.1 q) p.2))) = true ↔ _
  rw [visibleCore_exact]
  have exactModel := (TwoSAT.solve_eq_true_iff (directCore q p)).trans (and_iff_right (directCore_width q p))
  simp only [Bool.not_eq_true',Bool.eq_false_iff,Ne,exactModel]

theorem tests_exact {f : CNF Nat} {q : Clause Nat} :
    q ∈ tests f ↔ q.length ≤ 2 ∧ ∀ l ∈ q,l.1 ∈ f.vars := by
  unfold tests
  rw [mem_catalogue]
  simp [BinaryBankHull.names,CNF.mem_distinctVars]

theorem frame_exact {p : Input} {q : Clause Nat} :
    q ∈ frame (cache p.1) p.2 ↔ q ∈ tests p.1 ∧ ¬ (directCore q p).Satisfiable := by
  constructor
  · intro found
    unfold frame at found
    obtain ⟨e,listed,output⟩ := List.mem_map.mp found
    obtain ⟨seen,good⟩ := List.mem_filter.mp listed
    unfold cache at seen
    obtain ⟨d,used,identity⟩ := List.mem_map.mp seen
    subst e
    change d = q at output
    subst q
    exact ⟨used,(visible_refutes_iff d p).mp good⟩
  · rintro ⟨used,impossible⟩
    exact List.mem_map.mpr
      ⟨(q,tagged p.1 q),List.mem_filter.mpr ⟨List.mem_map_of_mem used,(visible_refutes_iff q p).mpr impossible⟩,rfl⟩

theorem frame_sound {p : Input} {a : Nat → Bool} (outer : (outsideRows p).eval a = true) :
    (frame (cache p.1) p.2).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q used
  cases ans : q.eval a
  · exact ((frame_exact.mp used).2 ⟨a,directCore_model ans outer⟩).elim
  · rfl

theorem frame_width (p : Input) : ∀ q ∈ frame (cache p.1) p.2,q.length ≤ 2 :=
  fun _ h => (tests_exact.mp (frame_exact.mp h).1).1

theorem tagged_count (f : CNF Nat) (q : Clause Nat) : (tagged f q).length ≤ f.length :=
  List.length_filterMap_le _ _

theorem cache_count (f : CNF Nat) :
    (cache f).length = 1 + 2*f.distinctVars.length + (2*f.distinctVars.length)^2 := by
  simpa [cache,tests,BinaryBankHull.names] using BinaryBankHull.catalogue_count [f]

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial
