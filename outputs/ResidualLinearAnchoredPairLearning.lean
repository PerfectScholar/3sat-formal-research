import ResidualLinearAnchoredPairCore

/-! Share the wide clauses before trying the three signed pivots of a source row. -/
namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe

open Cslib.Logic.PL Finset DistinctSupports
open ProjectionWidth ProjectionWidth.RelativeBorder
open PhaseSubclause (removeLiteral)
open LinearPivotUnitBinary (incident pins pins_support touches touches_exact incident_exact incident_binary_on_linear)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
  (base base_width check_model)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
  (full wideRows)

set_option maxHeartbeats 900000

abbrev Scoped := (CNF Nat × Row) × CNF Nat

def outside (p : CNF Nat × Row) : CNF Nat :=
  p.1.filter fun r => !touches (p.2,r) && 2 < r.length

def prepare (p : CNF Nat × Row) : Scoped := ((incident p,p.2),outside p)

def frame (p : Scoped × Literal Nat) : Frame :=
  (base (p.1.1.1.restrictList (pins (p.1.1.2,p.2))),p.1.2)

def probes (p : Scoped) : Row :=
  p.1.2.filter fun l => blocks (frame (p,l))

def learnAt (p : CNF Nat × Row) : CNF Nat :=
  if p.2.length == 3 then (probes (prepare p)).map (removeLiteral p.2) else []

def learned (f : CNF Nat) : CNF Nat := f.flatMap fun r => learnAt (f,r)

def enrich (f : CNF Nat) : CNF Nat := f ++ learned f

private theorem untouched {r : Row} {f : CNF Nat} (listed : r ∈ f) (ps : Row)
    (away : ∀ l ∈ ps,l.1 ∉ support r) : r ∈ f.restrictList ps := by
  induction ps generalizing f with
  | nil => exact listed
  | cons l ls ih =>
    apply ih ?_ (fun m hm => away m (List.mem_cons_of_mem _ hm))
    have off := away l List.mem_cons_self
    apply CNF.mem_restrict.mpr
    refine ⟨r,listed,fun h => off (support_mem.mpr ⟨l,h,rfl⟩),?_⟩
    apply List.filter_eq_self.mpr
    intro q used
    apply decide_eq_true
    intro same
    have name := congrArg (fun t : Literal Nat => t.1) same
    exact off (support_mem.mpr ⟨q,used,name⟩)

theorem outside_exact {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) {anchor : Row} {l : Literal Nat}
    (pivot : l ∈ anchor) (r : Row) :
    r ∈ outside (f,anchor) ↔ r ∈ wideRows (f.restrictList (pins (anchor,l))) := by
  constructor
  · intro listed
    obtain ⟨inF,keep⟩ := List.mem_filter.mp listed
    obtain ⟨no,wide⟩ := Bool.and_eq_true_iff.mp keep
    have apart : ∀ p ∈ pins (anchor,l),p.1 ∉ support r := by
      intro p hp seen
      have inAnchor : p.1 ∈ support anchor := (pins_support pivot) ▸
        List.mem_toFinset.mpr (List.mem_map_of_mem hp)
      have yes := touches_exact.mpr ⟨p.1,inAnchor,seen⟩
      simp [yes] at no
    exact List.mem_filter.mpr ⟨untouched inF _ apart,wide⟩
  · intro hr
    obtain ⟨listed,wide⟩ := List.mem_filter.mp hr
    obtain ⟨s,used,eq⟩ := restrict_view listed
    rw [pins_support pivot] at eq
    have sub : r.Sublist s := eq ▸ List.filter_sublist
    have width : 2 < r.length := of_decide_eq_true wide
    have equal := sub.eq_of_length (by have := sub.length_le; have := three s used; omega)
    refine List.mem_filter.mpr ⟨equal.symm ▸ used,Bool.and_eq_true_iff.mpr ⟨?_,wide⟩⟩
    apply Bool.eq_true_of_not_eq_false
    intro no
    obtain ⟨v,atAnchor,atRow⟩ := touches_exact.mp (by simpa using no : touches (anchor,r) = true)
    obtain ⟨q,inR,name⟩ := support_mem.mp atRow
    have survived : q ∈ withoutNames s (support anchor) := eq ▸ inR
    exact (of_decide_eq_true (List.mem_filter.mp survived).2) (name.symm ▸ atAnchor)

theorem probe_exact {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Row} (inF : r ∈ f)
    {l : Literal Nat} (pivot : l ∈ r) :
    blocks (frame (prepare (f,r),l)) = blocked (f.restrictList (pins (r,l))) := by
  apply Bool.eq_iff_iff.mpr
  rw [blocks_exact (base_width _),blocked_exact]
  apply conflicts_congr
  · intro t
    change t ∈ base ((incident (f,r)).restrictList (pins (r,l))) ↔
      t ∈ HornHull.binaryPart (f.restrictList (pins (r,l)))
    rw [incident_exact (fun s hs => (shape.1 s hs).1) pivot t]
    constructor
    · exact fun used => (List.mem_filter.mp used).1
    · intro used
      exact List.mem_filter.mpr ⟨used,decide_eq_true ((incident_binary_on_linear shape inF pivot used).le)⟩
  · exact outside_exact (fun s hs => (shape.1 s hs).1) pivot

private theorem restricted_model {f : CNF Nat} {ps : Row} {a : Nat → Bool}
    (model : f.eval a = true) (agrees : ∀ l ∈ ps,a l.1 = l.2) : (f.restrictList ps).eval a = true := by
  have same : CNF.applyAssignList ps a = a := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [CNF.applyAssignList_cons,ih (fun l hl => agrees l (List.mem_cons_of_mem _ hl)),
        ← agrees p List.mem_cons_self,Function.update_eq_self]
  rwa [CNF.eval_restrictList,same]

theorem probe_entails {f : CNF Nat} {r : Row} (listed : r ∈ f) {l : Literal Nat}
    (hit : blocks (frame (prepare (f,r),l)) = true) {a : Nat → Bool} (model : f.eval a = true) :
    (removeLiteral r l).eval a = true := by
  by_contra h
  have off (q : Literal Nat) (used : q ∈ removeLiteral r l) : a q.1 ≠ q.2 :=
    fun e => h ((Clause.eval_eq_true_iff ..).mpr ⟨q,used,e⟩)
  have hl : a l.1 = l.2 := by
    obtain ⟨q,hq,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r listed)
    by_cases eq : q = l
    · exact eq ▸ yes
    · exact (off q (List.mem_filter.mpr ⟨hq,bne_iff_ne.mpr eq⟩) yes).elim
  have vals : ∀ q ∈ pins (r,l),a q.1 = q.2 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | tail
    · exact hl
    · obtain ⟨p,used,rfl⟩ := List.mem_map.mp tail
      exact (BinaryClauseMinimum.negated_value a p).mpr (off p used)
  have localModel : (incident (f,r)).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun s hs => (CNF.eval_eq_true_iff ..).mp model s (List.mem_filter.mp hs).1
  have reduced := restricted_model localModel vals
  apply conflicts_sound ((blocks_exact (base_width _)).mp hit)
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun s hs => ?_⟩
  rcases List.mem_append.mp hs with low | wide
  · exact (CNF.eval_eq_true_iff ..).mp reduced s (List.mem_filter.mp low).1
  · exact (CNF.eval_eq_true_iff ..).mp model s (List.mem_filter.mp wide).1

theorem learned_exact (f : CNF Nat) (q : Row) :
    q ∈ learned f ↔ ∃ r ∈ f,r.length = 3 ∧ ∃ l ∈ r,
      blocks (frame (prepare (f,r),l)) = true ∧ removeLiteral r l = q := by
  rw [learned,List.mem_flatMap]
  apply exists_congr
  intro r
  by_cases h : r.length = 3 <;> simp [learnAt,h,probes,prepare,List.mem_map,List.mem_filter,and_assoc]

theorem enrich_model (f : CNF Nat) (a : Nat → Bool) : (enrich f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [enrich,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun h => ⟨h,(CNF.eval_eq_true_iff ..).mpr fun q hq => ?_⟩⟩
  obtain ⟨r,hr,_,l,_,hit,rfl⟩ := (learned_exact f q).mp hq
  exact probe_entails hr hit h

private theorem same_restriction (f : CNF Nat) {r : Row} {l : Literal Nat} {u v : Nat} {a b : Bool}
    (apart : u ≠ v) (lU : l.1 ≠ u) (lV : l.1 ≠ v) (body : (removeLiteral r l).Perm [(u,!a),(v,!b)]) :
    CNF.restrictList f (pins (r,l)) = ((f.restrictList (twoPins u v a b)).restrict l.1 l.2) := by
  have last : (pins (r,l)).Perm [l,(u,a),(v,b)] := by
    simpa only [pins,List.map_cons,List.map_nil,Unate.flip,Prod.fst,Prod.snd,Bool.not_not] using
      (body.map Unate.flip).cons l
  have moved : (pins (r,l)).Perm [(u,a),(v,b),l] :=
    last.trans (List.perm_middle (l₁ := [(u,a),(v,b)]) (l₂ := [])).symm
  have vars : ([(u,a),(v,b),l].map Prod.fst).Nodup := by simp [apart,lU.symm,lV.symm]
  exact restrict_permuted moved ((moved.map Prod.fst).nodup_iff.mpr vars) f

theorem learned_pair_iff {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat}
    (apart : u ≠ v) (a b : Bool) :
    (∃ q ∈ learned f,q.Perm [(u,!a),(v,!b)]) ↔
      ∃ l : Literal Nat,[l] ∈ f.restrictList (twoPins u v a b) ∧
        blocked ((f.restrictList (twoPins u v a b)).restrict l.1 l.2) = true := by
  constructor
  · rintro ⟨q,listed,body⟩
    obtain ⟨r,hr,_,l,pivot,yes,rfl⟩ := (learned_exact f q).mp listed
    obtain ⟨unit,_,lU,lV⟩ := unit_of_source shape hr pivot body
    refine ⟨l,unit,?_⟩
    rwa [probe_exact shape hr pivot,same_restriction f apart lU lV body] at yes
  · rintro ⟨l,unit,yes⟩
    obtain ⟨r,hr,pivot,body,lU,lV⟩ := source_of_unit shape apart unit
    have test : blocks (frame (prepare (f,r),l)) = true := by
      rwa [probe_exact shape hr pivot,same_restriction f apart lU lV body]
    exact ⟨removeLiteral r l,(learned_exact f _).mpr ⟨r,hr,(shape.1 r hr).1,l,pivot,test,rfl⟩,body⟩

theorem blocked_extends_one {f : CNF Nat} (old : SevenProbe.blocked f = true) : blocked f = true := by
  apply (blocked_exact f).mpr
  let o := GuardImplicationTable.build (base f)
  rcases Bool.or_eq_true_iff.mp old with no | localHit
  · left
    rintro ⟨a,model⟩
    have live := (check_model (base_width f) []).mpr ⟨a,model,by simp⟩
    change (!ProjectedPins.Shared.check o []) = true at no
    simp [o,live] at no
  · right
    obtain ⟨r,inF,h⟩ := List.any_eq_true.mp localHit
    obtain ⟨size,no⟩ := Bool.and_eq_true_iff.mp h
    have listed : r ∈ wideRows f := List.mem_filter.mpr ⟨inF,size⟩
    refine ⟨r,listed,r,listed,?_⟩
    rintro ⟨a,yes⟩
    have parts : (base f).eval a = true ∧ r.eval a = true := by
      simpa [full,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true] using yes
    have live := (SevenProbe.rowLive_exact (base_width f) r).mpr ⟨a,parts.1,parts.2⟩
    change !(SevenProbe.rowLive o r) = true at no
    simp [o,live] at no

theorem learns_one_wide {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat}
    (apart : u ≠ v) {a b : Bool} (old : SevenProbe.refutes (f,twoPins u v a b) = true) :
    ∃ q ∈ learned f,q.Perm [(u,!a),(v,!b)] := by
  apply (learned_pair_iff shape apart a b).mpr
  obtain ⟨r,listed,test⟩ := List.any_eq_true.mp old
  rcases r with _ | ⟨l,_ | ⟨m,ms⟩⟩
  · simp [SevenProbe.testUnit] at test
  · exact ⟨l,listed,blocked_extends_one test⟩
  · simp [SevenProbe.testUnit] at test

theorem blocked_complete {f : CNF Nat} (few : (wideRows f).length ≤ 2) :
    blocked f = true ↔ ¬ f.Satisfiable := by
  refine ⟨blocked_sound,fun no => (blocked_exact f).mpr ?_⟩
  have split (r : Row) (hr : r ∈ f) : r ∈ base f ∨ r ∈ wideRows f := by
    by_cases small : r.length ≤ 2
    · exact .inl (List.mem_filter.mpr ⟨hr,decide_eq_true small⟩)
    · exact .inr (List.mem_filter.mpr ⟨hr,decide_eq_true (by omega)⟩)
  have pair {r s : Row} (covered : ∀ t ∈ wideRows f,t ∈ ([r,s] : CNF Nat)) :
      ¬ (full (base f,r,s)).Satisfiable := by
    rintro ⟨a,model⟩
    apply no
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun t ht =>
      (CNF.eval_eq_true_iff ..).mp model t (List.mem_append.mpr ?_)⟩
    exact (split t ht).elim Or.inl (fun h => Or.inr (covered t h))
  cases list : wideRows f with
  | nil =>
    left
    rintro ⟨a,model⟩
    exact no ⟨a,(CNF.eval_eq_true_iff ..).mpr fun t ht =>
      (CNF.eval_eq_true_iff ..).mp model t ((split t ht).resolve_right (by simp [list]))⟩
  | cons r rs =>
    right
    rcases rs with _ | ⟨s,_ | ⟨t,ts⟩⟩
    · exact ⟨r,by simp,r,by simp,pair (by simp [list])⟩
    · exact ⟨r,by simp,s,by simp,pair (by simp [list])⟩
    · simp [list] at few

theorem learned_pair_exact_of_two_wide {f : CNF Nat} (shape : HornPair.LinearThree f)
    {u v : Nat} (apart : u ≠ v) {a b : Bool} {l : Literal Nat}
    (unit : [l] ∈ f.restrictList (twoPins u v a b))
    (few : (wideRows ((f.restrictList (twoPins u v a b)).restrict l.1 l.2)).length ≤ 2) :
    (∃ q ∈ learned f,q.Perm [(u,!a),(v,!b)]) ↔
      ¬ (f.restrictList (twoPins u v a b)).Satisfiable := by
  rw [learned_pair_iff shape apart a b]
  constructor
  · rintro ⟨m,unitM,yes⟩
    have same := unit_unique shape unitM unit
    subst m
    rintro ⟨value,model⟩
    have fixed : value l.1 = l.2 := by
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using (CNF.eval_eq_true_iff ..).mp model [l] unit
    exact blocked_sound yes ⟨value,by rwa [CNF.eval_restrict,← fixed,Function.update_eq_self]⟩
  · intro no
    refine ⟨l,unit,(blocked_complete few).mpr ?_⟩
    rintro ⟨value,model⟩
    exact no ⟨Function.update value l.1 l.2,by rwa [← CNF.eval_restrict]⟩

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.PairProbe
