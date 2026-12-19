import ResidualColourCrownSideRepairNative
import ResidualBinaryFramePolynomialNative

/-! Select one live endpoint per pair while checking that the induced image preserves every edge.
The choice problem has width two even when the original three-colour problem remains hard. -/
namespace CanonicalResidual.ColourApexFold.PairedRetraction

open Cslib.Logic.PL Cslib.Complexity
open BinaryFrameMonomials (center center_reads)

abbrev Input := Graph × List Edge

def covers (e : Edge) (v : Nat) : Bool := e.1 == v || e.2 == v

def options (pairs : List Edge) (v : Nat) : Edge :=
  (pairs.find? (fun e => covers e v)).getD (v,v)

def endpoint (e : Edge) (bit : Bool) : Nat := if bit then e.2 else e.1

def select (pairs : List Edge) (a : Nat → Bool) (v : Nat) : Nat :=
  let e := options pairs v
  endpoint e (a e.1)

def bits : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def excluded (q : Input) (e : Edge) (b : Bool × Bool) : CNF Nat :=
  let left := options q.2 e.1
  let right := options q.2 e.2
  if adjacent q.1 (endpoint left b.1) (endpoint right b.2) then []
  else [[(left.1,!b.1),(right.1,!b.2)]]

def rows (q : Input) (e : Edge) : CNF Nat := bits.flatMap (excluded q e)

def clauses (q : Input) : CNF Nat := q.1.2.flatMap (rows q)

def EdgePreserving (q : Input) (a : Nat → Bool) : Prop :=
  ∀ e ∈ q.1.2,adjacent q.1 (select q.2 a e.1) (select q.2 a e.2) = true

theorem covers_exact {e : Edge} {v : Nat} : covers e v = true ↔ v = e.1 ∨ v = e.2 := by
  simp only [covers,Bool.or_eq_true,beq_iff_eq]
  exact ⟨fun h => h.imp Eq.symm Eq.symm,fun h => h.imp Eq.symm Eq.symm⟩

private theorem all_bits (p : Bool × Bool) : p ∈ bits := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

private theorem forbid_exact (a : Nat → Bool) (v w : Nat) (b c : Bool) :
    Clause.eval a [(v,!b),(w,!c)] = true ↔ ¬(a v = b ∧ a w = c) := by
  cases av : a v <;> cases aw : a w <;> cases b <;> cases c <;> simp [Clause.eval_cons,Literal.eval,av,aw]

theorem clauses_width (q : Input) : ∀ c ∈ clauses q,c.length ≤ 2 := by
  intro c listed
  obtain ⟨e,_,fromEdge⟩ := List.mem_flatMap.mp listed
  obtain ⟨b,_,clause⟩ := List.mem_flatMap.mp fromEdge
  by_cases edge : adjacent q.1 (endpoint (options q.2 e.1) b.1) (endpoint (options q.2 e.2) b.2) = true
  · simp [excluded,edge] at clause
  · have eq : c = [((options q.2 e.1).1,!b.1),((options q.2 e.2).1,!b.2)] := by
      simpa [excluded,edge] using clause
    rw [eq]
    exact Nat.le_refl 2

theorem clauses_exact (q : Input) (a : Nat → Bool) : (clauses q).eval a = true ↔ EdgePreserving q a := by
  constructor
  · intro accepted e used
    let left := options q.2 e.1
    let right := options q.2 e.2
    let b := (a left.1,a right.1)
    by_contra no
    have bad : adjacent q.1 (endpoint left b.1) (endpoint right b.2) ≠ true := no
    have ignored : [(left.1,!b.1),(right.1,!b.2)] ∈ excluded q e b := by
      change [(left.1,!b.1),(right.1,!b.2)] ∈
        (if adjacent q.1 (endpoint left b.1) (endpoint right b.2) then [] else [[(left.1,!b.1),(right.1,!b.2)]])
      rw [ite_eq_right bad]
      exact List.mem_cons_self
    have row : [(left.1,!b.1),(right.1,!b.2)] ∈ rows q e := List.mem_flatMap.mpr ⟨b,all_bits b,ignored⟩
    have member : [(left.1,!b.1),(right.1,!b.2)] ∈ clauses q := List.mem_flatMap.mpr ⟨e,used,row⟩
    exact (forbid_exact ..).mp ((CNF.eval_eq_true_iff ..).mp accepted _ member) ⟨rfl,rfl⟩
  · intro preserved
    apply (CNF.eval_eq_true_iff ..).mpr
    intro clause used
    obtain ⟨e,edge,fromEdge⟩ := List.mem_flatMap.mp used
    obtain ⟨b,_,fromBits⟩ := List.mem_flatMap.mp fromEdge
    by_cases hit : adjacent q.1 (endpoint (options q.2 e.1) b.1) (endpoint (options q.2 e.2) b.2) = true
    · simp [excluded,hit] at fromBits
    · have eq : clause = [((options q.2 e.1).1,!b.1),((options q.2 e.2).1,!b.2)] := by
        simpa [excluded,hit] using fromBits
      rw [eq,forbid_exact]
      rintro ⟨first,second⟩
      apply hit
      simpa only [select,first,second] using preserved e edge

theorem solver_has_orientation (q : Input) : TwoSAT.solve (clauses q) = true ↔ ∃ a,EdgePreserving q a := by
  rw [TwoSAT.solve_eq_true_iff,and_iff_right (clauses_width q)]
  exact exists_congr (clauses_exact q)

def assignment (q : Input) : List Nat := center (clauses q)

theorem assignment_preserves {q : Input} (accepted : TwoSAT.solve (clauses q) = true) :
    EdgePreserving q (assignment q).contains := by
  have sat := ((TwoSAT.solve_eq_true_iff _).mp accepted).2
  apply (clauses_exact q _).mp
  change (clauses q).eval (center (clauses q)).contains = true
  rw [center_reads]
  exact TwoSAT.eval_assignment_of_satisfiable (clauses_width q) sat

def fixed (g : Graph) (f : Nat → Nat) : List Nat := g.1.filter fun v => f v == v

def closes (g : Graph) (f : Nat → Nat) : Bool := g.1.all fun v => (fixed g f).contains (f v)

theorem fixed_mem {g : Graph} {f : Nat → Nat} {v : Nat} : v ∈ fixed g f ↔ v ∈ g.1 ∧ f v = v := by
  simp only [fixed,List.mem_filter,beq_iff_eq]

theorem closes_exact {g : Graph} {f : Nat → Nat} : closes g f = true ↔ ∀ v ∈ g.1,f v ∈ fixed g f := by
  simp only [closes,List.all_eq_true,List.contains_iff_mem]

theorem induced_image_exact {g : Graph} {f : Nat → Nat} (closed : closes g f = true)
    (edgeMap : ∀ e ∈ g.2,adjacent g (f e.1) (f e.2) = true) (k : Nat) :
    Colourable (induce g (fixed g f)) k ↔ Colourable g k := by
  constructor
  · rintro ⟨paint,proper⟩
    refine ⟨paint ∘ f,?_⟩
    intro a ha b hb edge
    have first := closes_exact.mp closed a ha
    have second := closes_exact.mp closed b hb
    have hit := (adjacent_iff.mp edge).elim (edgeMap (a,b)) (fun back => (adjacent_symm ..).trans (edgeMap (b,a) back))
    exact proper _ first _ second ((induced_adjacent first second).trans hit)
  · rintro ⟨paint,proper⟩
    exact ⟨paint,fun a ha b hb edge => proper a (fixed_mem.mp ha).1 b (fixed_mem.mp hb).1
      ((induced_adjacent ha hb).symm.trans edge)⟩

def selectedMap (q : Input) : Nat → Nat := select q.2 (assignment q).contains

def tryFold (q : Input) : Option Graph :=
  if TwoSAT.solve (clauses q) then
    let f := selectedMap q
    let kept := fixed q.1 f
    if closes q.1 f && decide (kept.length < q.1.1.length) then some (induce q.1 kept) else none
  else none

theorem try_fold_exact {q : Input} {out : Graph} (hit : tryFold q = some out) (k : Nat) :
    Colourable out k ↔ Colourable q.1 k := by
  unfold tryFold at hit
  split at hit
  · rename_i accepts
    dsimp only at hit
    split at hit
    · rename_i good
      obtain rfl := Option.some.inj hit
      exact induced_image_exact (Bool.and_eq_true_iff.mp good).1 (assignment_preserves accepts) k
    · simp at hit
  · simp at hit

theorem try_fold_progress {q : Input} {out : Graph} (hit : tryFold q = some out) : out.1.length < q.1.1.length := by
  unfold tryFold at hit
  split at hit
  · dsimp only at hit
    split at hit
    · rename_i good
      obtain rfl := Option.some.inj hit
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp good).2
    · simp at hit
  · simp at hit

theorem try_fold_sublist {q : Input} {out : Graph} (hit : tryFold q = some out) : out.1.Sublist q.1.1 := by
  unfold tryFold at hit
  split at hit
  · dsimp only at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      exact List.filter_sublist
    · simp at hit
  · simp at hit

theorem try_fold_names {q : Input} {out : Graph} (hit : tryFold q = some out) : out.1 ⊆ q.1.1 :=
  (try_fold_sublist hit).subset

def Separated (g : Graph) (pairs : List Edge) : Prop :=
  (∀ e ∈ pairs,e.1 ∈ g.1 ∧ e.2 ∈ g.1 ∧ e.1 ≠ e.2) ∧
  ∀ e ∈ pairs,∀ h ∈ pairs,∀ v,covers e v = true → covers h v = true → e = h

theorem options_selected {g : Graph} {pairs : List Edge} (separate : Separated g pairs)
    {e : Edge} (used : e ∈ pairs) {v : Nat} (member : covers e v = true) : options pairs v = e := by
  cases scan : pairs.find? (fun h => covers h v) with
  | none => exact ((List.find?_eq_none.mp scan e used) member).elim
  | some h =>
    have coversV := List.find?_some (p := fun f : Edge => covers f v) scan
    have read := separate.2 h (List.mem_of_find?_eq_some scan) e used v coversV member
    simp [options,scan,read]

theorem selected_closed {g : Graph} {pairs : List Edge} (separate : Separated g pairs) (a : Nat → Bool) :
    closes g (select pairs a) = true := by
  apply closes_exact.mpr
  intro v live
  cases picked : pairs.find? (fun h => covers h v) with
  | none =>
    have self : select pairs a v = v := by
      simp [select,options,picked,endpoint]
    exact fixed_mem.mpr ⟨self.symm ▸ live,congrArg (select pairs a) self⟩
  | some e =>
    have used := List.mem_of_find?_eq_some picked
    have opts : options pairs v = e := by simp [options,picked]
    have selectAt : select pairs a v = endpoint e (a e.1) := by simp [select,opts]
    have livePair := separate.1 e used
    have member : covers e (endpoint e (a e.1)) = true := by cases a e.1 <;> simp [covers,endpoint]
    have selected : options pairs (select pairs a v) = e := by rw [selectAt]; exact options_selected separate used member
    refine fixed_mem.mpr ⟨?_,?_⟩
    · rw [selectAt]
      cases h : a e.1
      · exact livePair.1
      · exact livePair.2.1
    · calc
        select pairs a (select pairs a v) = endpoint e (a e.1) := by rw [select,selected]
        _ = select pairs a v := selectAt.symm

theorem selected_strict {g : Graph} {pairs : List Edge} (separate : Separated g pairs) (nonempty : pairs ≠ [])
    (a : Nat → Bool) : (fixed g (select pairs a)).length < g.1.length := by
  obtain ⟨e,used⟩ := List.exists_mem_of_ne_nil pairs nonempty
  obtain ⟨liveA,liveB,apart⟩ := separate.1 e used
  have front : options pairs e.1 = e := options_selected separate used (covers_exact.mpr (.inl rfl))
  have back : options pairs e.2 = e := options_selected separate used (covers_exact.mpr (.inr rfl))
  apply List.length_filter_lt_length_iff_exists.mpr
  cases h : a e.1
  · exact ⟨e.2,liveB,by simp [select,back,endpoint,h,apart]⟩
  · exact ⟨e.1,liveA,by simp [select,front,endpoint,h,apart.symm]⟩

theorem try_fold_complete {q : Input} (separate : Separated q.1 q.2) (nonempty : q.2 ≠ [])
    (existsMap : ∃ a,EdgePreserving q a) : ∃ out,tryFold q = some out := by
  have sat := (solver_has_orientation q).mpr existsMap
  have closes := selected_closed separate (assignment q).contains
  have short := selected_strict separate nonempty (assignment q).contains
  refine ⟨induce q.1 (fixed q.1 (selectedMap q)),?_⟩
  simp [tryFold,sat,selectedMap,closes,short]

end CanonicalResidual.ColourApexFold.PairedRetraction
