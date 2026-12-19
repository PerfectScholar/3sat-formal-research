import ResidualSignedIncidenceMatchingNative

/-! A connected signed-incidence component projects to at most one exterior clause. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.Component

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched matched_poly)

set_option maxHeartbeats 850000

def link (f : CNF Nat) (ns : Names) (p q : Row) : Prop :=
  p ∈ f ∧ q ∈ f ∧ ∃ l ∈ q, l.1 ∈ ns ∧ (l.1,!l.2) ∈ p

def Connected (f : CNF Nat) (ns : Names) : Prop :=
  ∀ p ∈ f,∀ q ∈ f,Relation.ReflTransGen (link f ns) p q

private def Steps (f : CNF Nat) (ns : Names) (root : Row) : Nat → Row → Prop
  | 0, q => root = q
  | n+1, q => ∃ p,Steps f ns root n p ∧ link f ns p q

private theorem has_length {f : CNF Nat} {ns : Names} {r q : Row}
    (path : Relation.ReflTransGen (link f ns) r q) :
    ∃ n,Steps f ns r n q := by
  induction path with
  | refl => exact ⟨0,rfl⟩
  | tail _ edge ih =>
    obtain ⟨n,prev⟩ := ih
    exact ⟨n+1,_,prev,edge⟩

noncomputable def rank (f : CNF Nat) (ns : Names) (root q : Row) : Nat := by
  classical
  exact if h : ∃ n,Steps f ns root n q then Nat.find h else 0

private theorem descends {f : CNF Nat} {ns : Names} {r q : Row}
    (chain : Relation.ReflTransGen (link f ns) r q) (apart : q ≠ r) :
    ∃ p,link f ns p q ∧ rank f ns r p < rank f ns r q := by
  classical
  have length := has_length chain
  have minimum := Nat.find_spec length
  have fresh : Nat.find length ≠ 0 := by
    intro eq
    rw [eq] at minimum
    exact apart minimum.symm
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero fresh
  rw [e] at minimum
  obtain ⟨p,before,edge⟩ := minimum
  have first : ∃ k,Steps f ns r k p := ⟨n,before⟩
  have lower := Nat.find_min' first before
  have pRank : rank f ns r p = Nat.find first := by unfold rank; rw [dite_eq_left first]
  have qRank : rank f ns r q = n+1 := by unfold rank; rw [dite_eq_left length,e]
  exact ⟨p,edge,by rw [pRank,qRank]; exact Nat.lt_succ_of_le lower⟩

theorem extend_from_root {f : CNF Nat} {ns : Names} (owners : ConsistentOwners f ns)
    (connected : Connected f ns) {root : Row} (rootOn : root ∈ f)
    (a : Nat → Bool) {literal : Literal Nat} (atRoot : literal ∈ root)
    (external : literal.1 ∉ ns) (truth : a literal.1 = literal.2) :
    ∃ b : Nat → Bool,(∀ v ∉ ns,b v = a v) ∧ f.eval b = true := by
  classical
  let D := {r : Row // r ∈ f ∧ r ≠ root}
  have available (i : D) :
      ∃ p ∈ f,∃ l ∈ i.val,l.1 ∈ ns ∧ (l.1,!l.2) ∈ p ∧ rank f ns root p < rank f ns root i.val := by
    obtain ⟨p,⟨pOn,_,l,lOn,inside,opposite⟩,less⟩ :=
      descends (connected root rootOn i.val i.2.1) i.2.2
    exact ⟨p,pOn,l,lOn,inside,opposite,less⟩
  choose parent parentOn pick pickOn internal opposite earlier using available
  have unique : Function.Injective (fun (i : D) => (pick i).1) := by
    intro i j eq
    apply Subtype.ext
    by_cases sameSign : (pick i).2 = (pick j).2
    · have lEq : pick i = pick j := Prod.ext eq sameSign
      exact owners (pick i) (internal i) i.val i.2.1 j.val j.2.1 (pickOn i) (lEq.symm ▸ pickOn j)
    · have flipped : (pick j).2 = !(pick i).2 := by
        cases h : (pick i).2 <;> cases k : (pick j).2 <;> simp_all
      have swapped : (pick i).2 = !(pick j).2 := by simp [flipped]
      have toI : pick j = ((pick i).1,!(pick i).2) := Prod.ext eq.symm flipped
      have toJ : pick i = ((pick j).1,!(pick j).2) := Prod.ext eq swapped
      have first := owners (pick j) (internal j) j.val j.2.1 (parent i) (parentOn i)
        (pickOn j) (toI.symm ▸ opposite i)
      have second := owners (pick i) (internal i) i.val i.2.1 (parent j) (parentOn j)
        (pickOn i) (toJ.symm ▸ opposite j)
      have downI := earlier i
      have downJ := earlier j
      rw [← first] at downI
      rw [← second] at downJ
      exact (Nat.lt_asymm downI downJ).elim
  let b (v : Nat) := if h : ∃ i : D,(pick i).1 = v then (pick (Classical.choose h)).2 else a v
  have agrees (v : Nat) (away : v ∉ ns) : b v = a v := by
    have no : ¬ ∃ i : D,(pick i).1 = v := fun ⟨i,eq⟩ => away (eq ▸ internal i)
    simp [b,no]
  refine ⟨b,agrees,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro q hq
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases atR : q = root
  · subst q
    exact ⟨literal,atRoot,(agrees _ external).trans truth⟩
  · let i : D := ⟨q,hq,atR⟩
    refine ⟨pick i,pickOn i,?_⟩
    have hit : ∃ j : D,(pick j).1 = (pick i).1 := ⟨i,rfl⟩
    have eq := unique (Classical.choose_spec hit)
    change (if h : ∃ j : D,(pick j).1 = (pick i).1 then (pick (Classical.choose h)).2
      else a (pick i).1) = (pick i).2
    rw [dite_eq_left hit]
    exact congrArg (fun j : D => (pick j).2) eq

def exteriorClause (f : CNF Nat) (ns : Names) : Clause Nat :=
  (f.flatten.filter (fun l => !ns.contains l.1)).dedup

def project (f : CNF Nat) (ns : Names) : CNF Nat :=
  if matched (board f ns) then [] else [exteriorClause f ns]

theorem exteriorClause_exact (f : CNF Nat) (ns : Names) (a : Nat → Bool) :
    (exteriorClause f ns).eval a = true ↔ ∃ r ∈ f,∃ l ∈ r,l.1 ∉ ns ∧ a l.1 = l.2 := by
  rw [Clause.eval_eq_true_iff]
  simp only [exteriorClause,List.mem_dedup,List.mem_filter,List.mem_flatten,
    Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨l,⟨⟨r,hr,hl⟩,out⟩,truth⟩
    exact ⟨r,hr,l,hl,fun h => out (List.contains_iff_mem.mpr h),truth⟩
  · rintro ⟨r,hr,l,hl,out,truth⟩
    exact ⟨l,⟨⟨r,hr,hl⟩,fun h => out (List.contains_iff_mem.mp h)⟩,truth⟩

theorem project_exact {f : CNF Nat} {ns : Names}
    (owners : ConsistentOwners f ns) (connected : Connected f ns) (a : Nat → Bool) :
    (project f ns).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ ns,b v = a v) ∧ f.eval b = true := by
  by_cases yes : matched (board f ns) = true
  · rw [project,ite_eq_left yes,CNF.eval_nil]
    refine ⟨fun _ => ?_,fun _ => rfl⟩
    obtain ⟨b,agree,model⟩ := matching_lift yes a
    refine ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨l,hl,_,goal⟩ := model r hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,goal⟩
  · rw [project,ite_eq_right yes,CNF.eval_cons,CNF.eval_nil,Bool.and_true,exteriorClause_exact]
    constructor
    · rintro ⟨root,hr,l,hl,off,goal⟩
      exact extend_from_root owners connected hr a hl off goal
    · rintro ⟨b,agree,model⟩
      by_contra missing
      apply yes
      apply matching_of_internal_model (b := b) owners
      intro r hr
      obtain ⟨l,hl,goal⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
      refine ⟨l,hl,?_,goal⟩
      exact Classical.byContradiction (fun away => missing ⟨r,hr,l,hl,away,(agree _ away).symm.trans goal⟩)

theorem project_at_most_one (f : CNF Nat) (ns : Names) : (project f ns).length ≤ 1 := by
  unfold project
  split <;> simp

theorem project_exterior {f : CNF Nat} {ns : Names} {r : Row} (used : r ∈ project f ns)
    {l : Literal Nat} (lit : l ∈ r) : l.1 ∉ ns := by
  unfold project at used
  split at used
  · exact (List.not_mem_nil used).elim
  · have same := List.mem_singleton.mp used
    subst r
    have present := (List.mem_filter.mp (List.mem_dedup.mp lit)).2
    intro internal
    rw [List.contains_iff_mem.mpr internal] at present
    contradiction

theorem project_literal_bound (f : CNF Nat) (ns : Names) :
    (project f ns).flatten.length ≤ f.flatten.length := by
  unfold project
  split
  · exact Nat.zero_le _
  · change (exteriorClause f ns ++ []).length ≤ f.flatten.length
    rw [List.append_nil]
    exact ((List.dedup_sublist _).trans List.filter_sublist).length_le

private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encList N
private abbrev C := encCNF
private abbrev A := encPair C K

theorem exteriorClause_poly : ComputableInPolyTime
    (fun p : CNF Nat × Names => exteriorClause p.1 p.2) A R := by
  let found := (flatten L).comp (fst C K)
  have remains : ComputableInPolyTime (fun p : (CNF Nat × Names) × Literal Nat =>
      !p.1.2.contains p.2.1) (encPair A L) encBool :=
    bool_not.comp (contains (fst A L).snd' (snd A L).fst')
  exact (AutarkyProfile.dedup_poly L).comp (filterWithInput
    (test := fun (p : CNF Nat × Names) l => !p.2.contains l.1) found remains)

theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × Names => project p.1 p.2) A C :=
  (matched_poly.comp board_poly).ite (const []) (cons' exteriorClause_poly (const []))

end CanonicalResidual.TwoTerminal.SignedIncidence.Component
