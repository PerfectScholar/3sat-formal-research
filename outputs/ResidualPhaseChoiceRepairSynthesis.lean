import ResidualPhaseChoiceRepairExact

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Domain Choice Relation State offer allowed Model Unique)
open BinaryAffine (Lit)

abbrev Entry := Choice × List Choice
abbrev Indexed := Entry × Nat

def candidates (before : Relation) (target : Choice) (d : Domain) (x : Lit) : List Choice :=
  if allowed before target (offer d x) then [offer d x]
  else (d.1.filter (fun y => allowed before target (offer d y))).map (offer d)

def entries (before : Relation) (target : Choice) (rows : List Domain) : List Entry :=
  rows.flatMap fun d => d.1.map fun x => (offer d x,candidates before target d x)

def slot (e : Indexed) (b : Bool) : Option Choice :=
  if b then e.1.2.tail.head? else e.1.2.head?

def image (e : Indexed) (b : Bool) : Choice := (slot e b).getD e.1.1

def compatible (rel : Relation) (i j : Indexed) (a b : Bool) : Bool :=
  ChoiceRepair.pairTest rel (i.1.1,image i a) (j.1.1,image j b)

def reject (bad : Bool) (clause : Clause Nat) : CNF Nat :=
  if bad then [clause] else []

def unary (i : Indexed) (a : Bool) : CNF Nat :=
  reject (slot i a).isNone [(i.2,!a)]

def binary (rel : Relation) (i j : Indexed) (a b : Bool) : CNF Nat :=
  reject (!compatible rel i j a b) [(i.2,!a),(j.2,!b)]

def pairs (rel : Relation) (i j : Indexed) : CNF Nat :=
  binary rel i j false false ++ binary rel i j false true ++
    binary rel i j true false ++ binary rel i j true true

def encode (rel : Relation) (es : List Indexed) : CNF Nat :=
  es.flatMap fun i => unary i false ++ unary i true ++ es.flatMap (pairs rel i)

def query (before : Relation) (target : Choice) (after : State) : CNF Nat :=
  encode after.2 (entries before target after.1).zipIdx

def check (before : Relation) (target : Choice) (after : State) : Bool :=
  TwoSAT.solve (query before target after)

def eligible (s : State) (r : Domain) : Bool :=
  let after := ChoiceHelly.project s r
  r.1.any fun z => check s.2 (offer r z) after

def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (ChoiceHelly.project s)
def sweep (s : State) : State := advance^[s.1.length] s
def run (table rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked table [] then some true
  else ChoicePair.decideResidual (sweep (ChoicePair.start table rows))
def attempt (f : CNF Nat) : Option Bool :=
  run (BinaryAffine.setup f).2 (ChoicePath.remaining f)
def refute (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ChoiceRepair.refute f)

def SlotModel (rel : Relation) (es : List Indexed) (set : Nat → Bool) : Prop :=
  (∀ i ∈ es, (slot i (set i.2)).isSome = true) ∧
  (∀ i ∈ es, ∀ j ∈ es, compatible rel i j (set i.2) (set j.2) = true)

def Simultaneous (rel : Relation) (es : List Indexed) (fix : Indexed → Choice) : Prop :=
  (∀ i ∈ es, fix i ∈ i.1.2) ∧
  (∀ i ∈ es, ∀ j ∈ es, ChoiceRepair.pairTest rel (i.1.1,fix i) (j.1.1,fix j) = true)

private theorem reject_member {bad : Bool} {clause q : Clause Nat} (used : q ∈ reject bad clause) :
    bad = true ∧ q = clause := by
  cases bad <;> simp [reject] at used ⊢
  exact used

theorem encode_width (rel : Relation) (es : List Indexed) :
    ∀ q ∈ encode rel es, q.length ≤ 2 := by
  intro q used
  obtain ⟨i,_,via⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp via with units | edges
  · rcases List.mem_append.mp units with low | high
    · rw [(reject_member low).2]
      exact (by decide : 1 ≤ 2)
    · rw [(reject_member high).2]
      exact (by decide : 1 ≤ 2)
  · obtain ⟨j,_,quad⟩ := List.mem_flatMap.mp edges
    rcases List.mem_append.mp quad with left | high
    · rcases List.mem_append.mp left with left | lower
      · rcases List.mem_append.mp left with a | b
        · rw [(reject_member a).2]
          exact (by decide : 2 ≤ 2)
        · rw [(reject_member b).2]
          exact (by decide : 2 ≤ 2)
      · rw [(reject_member lower).2]
        exact (by decide : 2 ≤ 2)
    · rw [(reject_member high).2]
      exact (by decide : 2 ≤ 2)

private theorem flatMap_eval {α : Type} (xs : List α) (f : α → CNF Nat) (set : Nat → Bool) :
    CNF.eval set (xs.flatMap f) = true ↔ ∀ x ∈ xs, (f x).eval set = true := by
  simp only [CNF.eval_eq_true_iff, List.mem_flatMap]
  exact ⟨fun h x hx q hq => h q ⟨x,hx,hq⟩,fun h q ⟨x,hx,hq⟩ => h x hx q hq⟩

private theorem unary_eval (i : Indexed) (a : Bool) (set : Nat → Bool) :
    (unary i a).eval set = true ↔ set i.2 = a → (slot i a).isSome = true := by
  unfold unary reject
  cases a <;> cases h : set i.2 <;> cases slot i _ <;>
    simp [h,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem binary_eval (rel : Relation) (i j : Indexed) (a b : Bool) (set : Nat → Bool) :
    (binary rel i j a b).eval set = true ↔ set i.2 = a → set j.2 = b → compatible rel i j a b = true := by
  unfold binary reject
  cases a <;> cases b <;> cases x : set i.2 <;> cases y : set j.2 <;> cases compatible rel i j _ _ <;>
    simp [x,y,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem unary_both (i : Indexed) (set : Nat → Bool) :
    CNF.eval set (unary i false ++ unary i true) = true ↔ (slot i (set i.2)).isSome = true := by
  simp only [CNF.eval_append,Bool.and_eq_true_iff,unary_eval]
  cases set i.2 <;> simp

private theorem pairs_eval (rel : Relation) (i j : Indexed) (set : Nat → Bool) :
    (pairs rel i j).eval set = true ↔ compatible rel i j (set i.2) (set j.2) = true := by
  simp only [pairs,CNF.eval_append,Bool.and_eq_true_iff,binary_eval]
  cases set i.2 <;> cases set j.2 <;> simp

theorem encode_exact (rel : Relation) (es : List Indexed) (set : Nat → Bool) :
    (encode rel es).eval set = true ↔ SlotModel rel es set := by
  simp only [encode,flatMap_eval,CNF.eval_append,Bool.and_eq_true_iff,pairs_eval,SlotModel]
  have units (i : Indexed) :
      ((unary i false).eval set = true ∧ (unary i true).eval set = true) ↔
        (slot i (set i.2)).isSome = true := by
    simpa only [CNF.eval_append,Bool.and_eq_true_iff] using unary_both i set
  constructor
  · intro all
    exact ⟨fun i hi => (units i).mp (all i hi).1,fun i hi => (all i hi).2⟩
  · intro all i hi
    exact ⟨(units i).mpr (all.1 i hi),all.2 i hi⟩

theorem slots_of_check {before : Relation} {target : Choice} {after : State} :
    check before target after = true ↔
      ∃ set, SlotModel after.2 (entries before target after.1).zipIdx set := by
  rw [check,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,query,
    and_iff_right (encode_width after.2 (entries before target after.1).zipIdx)]
  exact exists_congr (fun a => encode_exact _ _ a)

private theorem image_mem {i : Indexed} {b : Bool} (valid : (slot i b).isSome = true) :
    image i b ∈ i.1.2 := by
  cases hit : slot i b with
  | none => simp [hit] at valid
  | some a =>
    rw [image,hit,Option.getD_some]
    cases b
    · exact List.mem_of_mem_head? hit
    · exact List.mem_of_mem_tail (List.mem_of_mem_head? hit)

theorem realized {rel : Relation} {es : List Indexed} {set : Nat → Bool}
    (ok : SlotModel rel es set) : Simultaneous rel es (fun i => image i (set i.2)) :=
  ⟨fun i hi => image_mem (ok.1 i hi),ok.2⟩

private theorem choose_slot {i : Indexed} {a : Choice} (width : i.1.2.length ≤ 2)
    (used : a ∈ i.1.2) : ∃ b, slot i b = some a := by
  rcases i with ⟨⟨x,c⟩,n⟩
  rcases c with _ | ⟨p,_ | ⟨q,_ | ⟨r,rest⟩⟩⟩
  · simp at used
  · simp at used
    exact ⟨false,by simp [slot,used]⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with eq | eq
    · exact ⟨false,by simp [slot,eq]⟩
    · exact ⟨true,by simp [slot,eq]⟩
  · simp only [List.length_cons] at width
    omega

theorem slots_complete {rel : Relation} {es : List Entry} {fix : Indexed → Choice}
    (width : ∀ i ∈ es.zipIdx, i.1.2.length ≤ 2) (ok : Simultaneous rel es.zipIdx fix) :
    ∃ set, SlotModel rel es.zipIdx set := by
  classical
  let set (k : Nat) := if ∃ i ∈ es.zipIdx, i.2 = k ∧ slot i false = some (fix i) then false else true
  have id_eq {i j : Indexed} (hi : i ∈ es.zipIdx) (hj : j ∈ es.zipIdx)
      (same : i.2 = j.2) : i = j := by
    have a := List.mem_zipIdx_iff_getElem?.mp hi
    have b := List.mem_zipIdx_iff_getElem?.mp hj
    rw [same,b] at a
    exact Prod.ext (Option.some.inj a.symm) same
  have chosen (i : Indexed) (hi : i ∈ es.zipIdx) : slot i (set i.2) = some (fix i) := by
    by_cases low : slot i false = some (fix i)
    · rw [show set i.2 = false from ite_eq_left ⟨i,hi,rfl,low⟩]
      exact low
    · have no : ¬ ∃ j ∈ es.zipIdx, j.2 = i.2 ∧ slot j false = some (fix j) := by
        rintro ⟨j,hj,same,hit⟩
        exact low (id_eq hj hi same ▸ hit)
      rw [show set i.2 = true from ite_eq_right no]
      obtain ⟨b,hit⟩ := choose_slot (width i hi) (ok.1 i hi)
      cases b
      · exact (low hit).elim
      · exact hit
  refine ⟨set,fun i hi => by simp [chosen i hi],?_⟩
  intro i hi j hj
  simpa [compatible,image,chosen i hi,chosen j hj] using ok.2 i hi j hj

theorem candidates_width {before : Relation} {target : Choice} {d : Domain} {x : Lit}
    (width : d.1.length ≤ 3) (used : x ∈ d.1) : (candidates before target d x).length ≤ 2 := by
  by_cases pass : allowed before target (offer d x) = true
  · simp [candidates,pass]
  · have less : (d.1.filter fun y => allowed before target (offer d y)).length < d.1.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,used,by simpa using pass⟩
    simp only [candidates,ite_eq_right pass,List.length_map]
    omega

theorem check_exact {before : Relation} {target : Choice} {after : State}
    (width : ∀ d ∈ after.1, d.1.length ≤ 3) :
    check before target after = true ↔
      ∃ fix, Simultaneous after.2 (entries before target after.1).zipIdx fix := by
  rw [slots_of_check]
  constructor
  · rintro ⟨set,ok⟩
    exact ⟨_,realized ok⟩
  · rintro ⟨fix,ok⟩
    apply slots_complete _ ok
    intro i hi
    obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp (List.fst_mem_of_mem_zipIdx hi)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp found
    simpa [← eq] using candidates_width (before := before) (target := target) (width d hd) hx

end CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.check_exact
