import ResidualSettledCirculantBarrier

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

abbrev Edge := Nat × Nat
abbrev LiteralPair := Literal Nat × Literal Nat
abbrev Scores := List (Edge × Nat)

def hasName (r : Clause Nat) (v : Nat) : Bool := (r.map Prod.fst).contains v

def adjacent (f : Formula) (u v : Nat) : Bool :=
  (u != v) && f.any (fun r => hasName r u && hasName r v)

def common (f : Formula) (u v : Nat) : List Nat :=
  f.distinctVars.filter (fun w => adjacent f u w && adjacent f v w)

def score (f : Formula) (u v : Nat) : Nat := (common f u v).length

def indexEdges (xs : List Nat) : List Edge := xs.flatMap (fun u => xs.map (u,·))

def scores (f : Formula) : Scores :=
  (indexEdges f.distinctVars).map (fun e => (e,score f e.1 e.2))

def lookup (s : Scores) (e : Edge) : Nat :=
  ((s.find? (fun entry => entry.1 == e)).map Prod.snd).getD 0

def candidates (r : Clause Nat) : List LiteralPair :=
  r.flatMap (fun a => (r.filter (fun b => a.1 != b.1)).map (a,·))

def scorePairs (s : Scores) (r : Clause Nat) : List (LiteralPair × Nat) :=
  (candidates r).map (fun p => (p,lookup s (p.1.1,p.2.1)))

def winners (xs : List (LiteralPair × Nat)) : List (LiteralPair × Nat) :=
  xs.filter (fun p => xs.all (fun q => decide (q.2 ≤ p.2)))

def pairClause (p : LiteralPair) : Clause Nat := [p.1,p.2]

def binaryRow (s : Scores) (r : Clause Nat) : Formula :=
  if r.length ≤ 2 then [r]
  else
    let kept := winners (scorePairs s r)
    if kept.isEmpty then [[]] else kept.map (fun p => pairClause p.1)

def binary (f : Formula) : Formula := f.flatMap (binaryRow (scores f))

def probe (f : Formula) : Option Bool :=
  if TwoSAT.solve (binary f) then some true else none

theorem hasName_iff {r : Clause Nat} {v : Nat} :
    hasName r v = true ↔ ∃ b : Bool,(v,b) ∈ r := by
  rw [hasName,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨⟨w,b⟩,seen,rfl⟩
    exact ⟨b,seen⟩
  · rintro ⟨b,seen⟩
    exact ⟨(v,b),seen,rfl⟩

theorem adjacent_iff {f : Formula} {u v : Nat} :
    adjacent f u v = true ↔ u ≠ v ∧
      ∃ r ∈ f, (∃ b : Bool,(u,b) ∈ r) ∧ (∃ b : Bool,(v,b) ∈ r) := by
  simp [adjacent,List.any_eq_true,hasName_iff]

theorem adjacent_symmetric (f : Formula) (u v : Nat) : adjacent f u v = adjacent f v u := by
  rw [Bool.eq_iff_iff,adjacent_iff,adjacent_iff]
  aesop

theorem score_symmetric (f : Formula) (u v : Nat) : score f u v = score f v u := by
  simp only [score,common,Bool.and_comm]

theorem lookup_score {f : Formula} {u v : Nat} (hu : u ∈ f.distinctVars) (hv : v ∈ f.distinctVars) :
    lookup (scores f) (u,v) = score f u v := by
  unfold lookup
  cases h : (scores f).find? (fun entry => entry.1 == (u,v)) with
  | none =>
    have e : (u,v) ∈ indexEdges f.distinctVars := List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩
    have entry : ((u,v),score f u v) ∈ scores f := List.mem_map_of_mem e
    exact False.elim (List.find?_eq_none.mp h _ entry (by simp))
  | some p =>
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have eq := beq_iff_eq.mp (List.find?_some (p := fun entry : Edge × Nat => entry.1 == (u,v)) h)
    change e = (u,v) at eq
    subst e
    rfl

theorem candidates_iff {r : Clause Nat} {p : LiteralPair} :
    p ∈ candidates r ↔ p.1 ∈ r ∧ p.2 ∈ r ∧ p.1.1 ≠ p.2.1 := by
  cases p with
  | mk a b =>
    simp only [candidates,List.mem_flatMap,List.mem_map,List.mem_filter,ne_eq,Prod.mk.injEq,
      bne_iff_ne]
    constructor
    · rintro ⟨c,hc,d,⟨hd,hne⟩,rfl,rfl⟩
      exact ⟨hc,hd,hne⟩
    · rintro ⟨ha,hb,hne⟩
      exact ⟨a,ha,b,⟨hb,hne⟩,rfl,rfl⟩

theorem scorePairs_iff {s : Scores} {r : Clause Nat} {p : LiteralPair} {k : Nat} :
    (p,k) ∈ scorePairs s r ↔ p ∈ candidates r ∧ lookup s (p.1.1,p.2.1) = k := by
  rw [scorePairs,List.mem_map]
  constructor
  · rintro ⟨q,listed,eq⟩
    have same : q = p := congrArg Prod.fst eq
    subst q
    exact ⟨listed,congrArg Prod.snd eq⟩
  · rintro ⟨listed,rfl⟩
    exact ⟨p,listed,rfl⟩

theorem winners_iff {xs : List (LiteralPair × Nat)} {p : LiteralPair × Nat} :
    p ∈ winners xs ↔ p ∈ xs ∧ ∀ q ∈ xs, q.2 ≤ p.2 := by
  simp [winners,List.all_eq_true]

theorem candidate_belongs {f : Formula} {r : Clause Nat} {p : LiteralPair}
    (hr : r ∈ f) (hp : p ∈ candidates r) :
    lookup (scores f) (p.1.1,p.2.1) = score f p.1.1 p.2.1 := by
  obtain ⟨ha,hb,_⟩ := candidates_iff.mp hp
  exact lookup_score
    (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,p.1.2,p.1.eta ▸ ha⟩))
    (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,p.2.2,p.2.eta ▸ hb⟩))

private theorem binaryRow_width (s : Scores) (r : Clause Nat) :
    ∀ p ∈ binaryRow s r,p.length ≤ 2 := by
  unfold binaryRow
  by_cases small : r.length ≤ 2
  · simp [small]
  · simp only [ite_eq_right small]
    split
    · simp
    · intro p member
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
      exact le_rfl

theorem binary_width (f : Formula) : ∀ r ∈ binary f,r.length ≤ 2 := by
  intro r hr
  obtain ⟨src,_,member⟩ := List.mem_flatMap.mp hr
  exact binaryRow_width _ src r member

private theorem binaryRow_links (s : Scores) (r : Clause Nat) :
    ∃ p ∈ binaryRow s r, p ⊆ r := by
  unfold binaryRow
  by_cases small : r.length ≤ 2
  · exact ⟨r,by simp [small],fun _ => id⟩
  · simp only [ite_eq_right small]
    cases h : winners (scorePairs s r) with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons p ps =>
      have hp : p ∈ winners (scorePairs s r) := h.symm ▸ List.mem_cons_self
      obtain ⟨literal,_⟩ := scorePairs_iff.mp (winners_iff.mp hp).1
      obtain ⟨first,second,_⟩ := candidates_iff.mp literal
      refine ⟨pairClause p.1,by simp,?_⟩
      intro l used
      have who : l = p.1.1 ∨ l = p.1.2 := by simpa [pairClause] using used
      rcases who with rfl | rfl <;> assumption

theorem probe_sound {f : Formula} {b : Bool} (accepted : probe f = some b) : b = true ∧ f.Satisfiable := by
  unfold probe at accepted
  split at accepted
  · rename_i solved
    obtain ⟨a,model⟩ := (CanonicalResidual.PhaseEnvelopes.twoSAT_correct (binary_width f)).mp solved
    refine ⟨(Option.some.inj accepted).symm,⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
    intro r hr
    obtain ⟨p,listed,sub⟩ := binaryRow_links (scores f) r
    have hp := (CNF.eval_eq_true_iff ..).mp model p (List.mem_flatMap.mpr ⟨r,hr,listed⟩)
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp hp
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,hit⟩
  · cases accepted

theorem probe_of_model {f : Formula} {a : Nat → Bool}
    (small : ∀ r ∈ f, r.length ≤ 2 → r.eval a = true)
    (large : ∀ r ∈ f, 2 < r.length → (winners (scorePairs (scores f) r)).isEmpty = false ∧
      ∀ p ∈ winners (scorePairs (scores f) r), (pairClause p.1).eval a = true) :
    probe f = some true := by
  have model : (binary f).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q used
    obtain ⟨r,hr,selected⟩ := List.mem_flatMap.mp used
    by_cases fits : r.length ≤ 2
    · have eq : q = r := by simpa [binaryRow,fits] using selected
      exact eq.symm ▸ small r hr fits
    · obtain ⟨notEmpty,holds⟩ := large r hr (by omega)
      simp only [binaryRow,ite_eq_right fits,notEmpty,Bool.false_eq_true,ite_false] at selected
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp selected
      exact holds _ hp
  exact ite_eq_left ((CanonicalResidual.PhaseEnvelopes.twoSAT_correct (binary_width f)).mpr ⟨a,model⟩)

#print axioms adjacent_iff
#print axioms lookup_score
#print axioms candidates_iff
#print axioms probe_sound
#print axioms probe_of_model

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
