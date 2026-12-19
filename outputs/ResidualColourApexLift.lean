import ResidualColourApexFoldNative

/-! Keep all representative choices as states and look for a two-colour obstruction. -/
namespace CanonicalResidual.ColourApexFold.ApexLift

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 1550000

abbrev Pack := Graph × (List Nat × Nat)

def bound (g : Graph) : Nat := g.1.foldl max 0 + 1
def label (n u s : Nat) : Nat := n*u+s

def prepare (g : Graph) (apex : Nat) : Pack := (g,shadows g apex,bound g)

def states (p : Pack) : List Nat := p.1.1.flatMap fun u => p.2.1.map (label p.2.2 u)

def mates (p : Pack) (v : Nat) : List Nat := p.2.1.filter fun t => adjacent p.1 t v

def along (p : Pack) (e : Edge) : List Edge :=
  let first := mates p e.2
  let next := mates p e.1
  first.flatMap fun t => next.map fun s => (label p.2.2 e.1 t,label p.2.2 e.2 s)

def inScope (vs : List Nat) (e : Edge) : Bool := vs.contains e.1 && vs.contains e.2

def build (p : Pack) : Graph := (states p,(p.1.2.filter (inScope p.1.1)).flatMap (along p))

def lift (g : Graph) (apex : Nat) : Graph := build (prepare g apex)

def star (n : Nat) (e : Edge) (left right : List Nat) : List Edge :=
  match left, right with
  | t :: ts, s :: ss =>
    ((t :: ts).map fun l => (label n e.1 l,label n e.2 s)) ++
      (ss.map fun r => (label n e.1 t,label n e.2 r))
  | _, _ => []

def sparseAlong (p : Pack) (e : Edge) : List Edge := star p.2.2 e (mates p e.2) (mates p e.1)

def sparseBuild (p : Pack) : Graph := (states p,(p.1.2.filter (inScope p.1.1)).flatMap (sparseAlong p))

def sparse (g : Graph) (apex : Nat) : Graph := sparseBuild (prepare g apex)

private theorem le_fold_max (xs : List Nat) (start : Nat) (x : Nat) (lower : x ≤ start ∨ x ∈ xs) :
    x ≤ xs.foldl max start := by
  induction xs generalizing start with
  | nil => simpa using lower
  | cons head rest ih =>
    change x ≤ rest.foldl max (max start head)
    apply ih
    rcases lower with h | h
    · exact .inl (h.trans (le_max_left ..))
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl (le_max_right ..)
      · exact .inr h

theorem below_bound {g : Graph} {x : Nat} (used : x ∈ g.1) : x < bound g :=
  Nat.lt_succ_of_le (le_fold_max _ _ _ (.inr used))

theorem label_read {n u t : Nat} (live : t < n) : label n u t / n = u ∧ label n u t % n = t := by
  have positive : 0 < n := Nat.zero_lt_of_lt live
  simp [label,Nat.mul_add_div positive,Nat.mod_eq_of_lt live,Nat.div_eq_of_lt live]

theorem state_mem {g : Graph} {apex u t : Nat} (old : u ∈ g.1) (rep : t ∈ shadows g apex) :
    label (bound g) u t ∈ (lift g apex).1 :=
  List.mem_flatMap.mpr ⟨u,old,List.mem_map_of_mem rep⟩

def Supports (g : Graph) (apex u v t s : Nat) : Prop :=
  u ∈ g.1 ∧ v ∈ g.1 ∧ t ∈ shadows g apex ∧ s ∈ shadows g apex ∧
    adjacent g t v = true ∧ adjacent g s u = true

theorem lift_edge_data {g : Graph} {apex : Nat} {key : Edge} (used : key ∈ (lift g apex).2) :
    ∃ u v t s,(u,v) ∈ g.2 ∧ Supports g apex u v t s ∧
      key = (label (bound g) u t,label (bound g) v s) := by
  obtain ⟨e,he,origin⟩ := List.mem_flatMap.mp used
  obtain ⟨tag,ht,inside⟩ := List.mem_flatMap.mp origin
  obtain ⟨other,ho,eq⟩ := List.mem_map.mp inside
  obtain ⟨inGraph,proper⟩ := List.mem_filter.mp he
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp proper
  obtain ⟨head,headLink⟩ := List.mem_filter.mp ht
  obtain ⟨tail,tailLink⟩ := List.mem_filter.mp ho
  exact ⟨e.1,e.2,tag,other,inGraph,⟨List.contains_iff_mem.mp hu,List.contains_iff_mem.mp hv,
    head,tail,headLink,tailLink⟩,eq.symm⟩

theorem lift_edge_of {g : Graph} {apex u v t s : Nat} (edge : (u,v) ∈ g.2)
    (possible : Supports g apex u v t s) : (label (bound g) u t,label (bound g) v s) ∈ (lift g apex).2 := by
  obtain ⟨hu,hv,ht,hs,first,next⟩ := possible
  have good : inScope g.1 (u,v) = true := Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr hu,List.contains_iff_mem.mpr hv⟩
  exact List.mem_flatMap.mpr ⟨(u,v),List.mem_filter.mpr ⟨edge,good⟩,
    List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨ht,first⟩,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hs,next⟩)⟩⟩

theorem lift_has_link {g : Graph} {apex u v t s : Nat} (edge : adjacent g u v = true)
    (possible : Supports g apex u v t s) : adjacent (lift g apex) (label (bound g) u t) (label (bound g) v s) = true := by
  apply adjacent_iff.mpr
  rcases adjacent_iff.mp edge with same | swapped
  · exact .inl (lift_edge_of same possible)
  · obtain ⟨hu,hv,ht,hs,first,next⟩ := possible
    exact .inr (lift_edge_of swapped ⟨hv,hu,hs,ht,next,first⟩)

theorem lift_scoped (g : Graph) (apex : Nat) : ∀ e ∈ (lift g apex).2,e.1 ∈ (lift g apex).1 ∧ e.2 ∈ (lift g apex).1 := by
  intro e used
  obtain ⟨u,v,t,s,_,⟨hu,hv,ht,hs,_,_⟩,rfl⟩ := lift_edge_data used
  exact ⟨state_mem hu ht,state_mem hv hs⟩

theorem star_bound (n : Nat) (e : Edge) (left right : List Nat) : (star n e left right).length ≤ left.length + right.length := by
  cases left <;> cases right <;> simp [star]
  omega

theorem sparse_along_bound (p : Pack) (e : Edge) : (sparseAlong p e).length ≤ 2*p.2.1.length := by
  have first := List.length_filter_le (adjacent p.1 · e.2) p.2.1
  have next := List.length_filter_le (adjacent p.1 · e.1) p.2.1
  have both := star_bound p.2.2 e (mates p e.2) (mates p e.1)
  change (mates p e.2).length ≤ p.2.1.length at first
  change (mates p e.1).length ≤ p.2.1.length at next
  exact both.trans (by omega)

private theorem star_in_product {p : Pack} {e key : Edge} (kept : key ∈ sparseAlong p e) : key ∈ along p e := by
  unfold sparseAlong at kept
  unfold along
  generalize mates p e.2 = left at kept ⊢
  generalize mates p e.1 = right at kept ⊢
  cases left with
  | nil => simp [star] at kept
  | cons t ts =>
    cases right with
    | nil => simp [star] at kept
    | cons s ss =>
      rcases List.mem_append.mp kept with first | next
      · obtain ⟨u,active,rfl⟩ := List.mem_map.mp first
        exact List.mem_flatMap.mpr ⟨u,active,List.mem_map_of_mem List.mem_cons_self⟩
      · obtain ⟨v,active,rfl⟩ := List.mem_map.mp next
        exact List.mem_flatMap.mpr ⟨t,List.mem_cons_self,List.mem_map_of_mem (List.mem_cons_of_mem _ active)⟩

private theorem sparse_edges_subset (g : Graph) (apex : Nat) : (sparse g apex).2 ⊆ (lift g apex).2 := by
  intro e used
  obtain ⟨old,inside,h⟩ := List.mem_flatMap.mp used
  exact List.mem_flatMap.mpr ⟨old,inside,star_in_product h⟩

theorem sparse_scoped (g : Graph) (apex : Nat) : ∀ e ∈ (sparse g apex).2,e.1 ∈ (sparse g apex).1 ∧ e.2 ∈ (sparse g apex).1 :=
  fun e used => lift_scoped g apex e (sparse_edges_subset g apex used)

private theorem opposite_chain (a b c d : Fin 2) : a ≠ b → c ≠ b → c ≠ d → a ≠ d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem full_product_from_star (n : Nat) (e : Edge) (xs ys : List Nat) (a : Nat → Fin 2)
    (small : ∀ ed ∈ star n e xs ys,a ed.1 ≠ a ed.2) :
    ∀ x ∈ xs,∀ y ∈ ys,a (label n e.1 x) ≠ a (label n e.2 y) := by
  intro x hx y hy
  cases xs with
  | nil => simp at hx
  | cons t ts =>
    cases ys with
    | nil => simp at hy
    | cons s ss =>
      have leftEdge (l : Nat) (present : l ∈ t :: ts) :
          (label n e.1 l,label n e.2 s) ∈ star n e (t :: ts) (s :: ss) :=
        List.mem_append_left _ (List.mem_map_of_mem present)
      have near := small _ (leftEdge x hx)
      rcases List.mem_cons.mp hy with rfl | rest
      · exact near
      · have far : (label n e.1 t,label n e.2 y) ∈ star n e (t :: ts) (s :: ss) :=
          List.mem_append_right _ (List.mem_map_of_mem rest)
        have middle := small (label n e.1 t,label n e.2 s) (leftEdge t List.mem_cons_self)
        have outer := small (label n e.1 t,label n e.2 y) far
        exact opposite_chain _ _ _ _ near middle outer

theorem sparse_two_exact (g : Graph) (apex : Nat) : Colourable (sparse g apex) 2 ↔ Colourable (lift g apex) 2 := by
  constructor
  · rintro ⟨a,paint⟩
    have drawn (key : Edge) (used : key ∈ (lift g apex).2) : a key.1 ≠ a key.2 := by
      let p := prepare g apex
      obtain ⟨e,he,inside⟩ := List.mem_flatMap.mp used
      change key ∈ along p e at inside
      obtain ⟨u,hu,finish⟩ := List.mem_flatMap.mp inside
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp finish
      apply full_product_from_star p.2.2 e (mates p e.2) (mates p e.1) a ?_ u hu v hv
      intro ed hed
      have fromStar : ed ∈ (sparse g apex).2 := List.mem_flatMap.mpr ⟨e,he,hed⟩
      have both := sparse_scoped g apex ed fromStar
      exact paint _ both.1 _ both.2 (adjacent_iff.mpr (.inl fromStar))
    refine ⟨a,fun u _ v _ linked => ?_⟩
    rcases adjacent_iff.mp linked with direct | reversed
    · exact drawn (u,v) direct
    · exact (drawn (v,u) reversed).symm
  · rintro ⟨a,paint⟩
    refine ⟨a,fun u hu v hv linked => paint u hu v hv (adjacent_iff.mpr ?_)⟩
    rcases adjacent_iff.mp linked with direct | reversed
    · exact .inl (sparse_edges_subset g apex direct)
    · exact .inr (sparse_edges_subset g apex reversed)

theorem lift_colourable {g : Graph} {apex k : Nat} (positive : 0 < k) (member : apex ∈ g.1)
    (possible : Colourable g (k+1)) : Colourable (lift g apex) k := by
  obtain ⟨a,paint⟩ := possible
  let bad := a apex
  let pick (u t : Nat) := if a u = bad then a t else a u
  have safe (u t : Nat) (ht : t ∈ shadows g apex) : pick u t ≠ bad := by
    by_cases hit : a u = bad
    · obtain ⟨inGraph,edge⟩ := mem_shadows.mp ht
      simpa [pick,hit,bad] using (paint apex member t inGraph edge).symm
    · simp [pick,hit]
  let fixed (key : Nat) : Fin k :=
    let c := pick (key / bound g) (key % bound g)
    if h : c ≠ bad then compress bad c h else ⟨0,positive⟩
  have reads (u t : Nat) (ht : t ∈ shadows g apex) :
      fixed (label (bound g) u t) = compress bad (pick u t) (safe u t ht) := by
    have ⟨first,next⟩ := label_read (u := u) (below_bound (mem_shadows.mp ht).1)
    simp only [fixed,first,next,dite_eq_left (safe u t ht)]
  have distinct (u v t s : Nat) (linked : adjacent g u v = true) (support : Supports g apex u v t s) :
      pick u t ≠ pick v s := by
    obtain ⟨hu,hv,ht,hs,cross,other⟩ := support
    have old := paint u hu v hv linked
    by_cases left : a u = bad <;> by_cases right : a v = bad
    · exact (old (left.trans right.symm)).elim
    · simpa [pick,left,right] using paint t (mem_shadows.mp ht).1 v hv cross
    · simpa [pick,left,right] using (paint s (mem_shadows.mp hs).1 u hu other).symm
    · simpa [pick,left,right] using old
  have proper (e : Edge) (he : e ∈ (lift g apex).2) : fixed e.1 ≠ fixed e.2 := by
    obtain ⟨u,v,t,s,edge,valid,rfl⟩ := lift_edge_data he
    have ht := valid.2.2.1
    have hs := valid.2.2.2.1
    change fixed (label (bound g) u t) ≠ fixed (label (bound g) v s)
    rw [reads u t ht,reads v s hs]
    exact compress_ne (safe u t ht) (safe v s hs) (distinct _ _ _ _ (adjacent_iff.mpr (.inl edge)) valid)
  refine ⟨fixed,fun x _ y _ edge => ?_⟩
  rcases adjacent_iff.mp edge with forward | backward
  · exact proper (x,y) forward
  · exact (proper (y,x) backward).symm

theorem base_lifts {g : Graph} {apex k : Nat} (can : eligible g apex = true)
    (possible : Colourable (lift g apex) k) : Colourable (reduced g apex) k := by
  obtain ⟨a,paint⟩ := possible
  obtain ⟨_,_,_,cover⟩ := eligible_iff.mp can
  classical
  let rep (u : Nat) (hu : u ∈ base g apex) := Classical.choose (cover u hu)
  let restrict (u : Nat) := if h : u ∈ base g apex then a (label (bound g) u (rep u h)) else a 0
  refine ⟨restrict,?_⟩
  intro u hu v hv link
  change u ∈ base g apex at hu
  change v ∈ base g apex at hv
  have original : adjacent g u v = true := by simpa [reduced,induced_adjacent hu hv] using link
  have first := Classical.choose_spec (cover u hu)
  have next := Classical.choose_spec (cover v hv)
  have fromU := (mem_base.mp hu).1
  have fromV := (mem_base.mp hv).1
  have valid : Supports g apex u v (rep u hu) (rep v hv) :=
    ⟨fromU,fromV,first.1,next.1,first.2 v hv original,next.2 u hu ((adjacent_symm g u v) ▸ original)⟩
  have clash := paint _ (state_mem fromU first.1) _ (state_mem fromV next.1) (lift_has_link original valid)
  simpa only [restrict,dite_eq_left hu,dite_eq_left hv] using clash

def rejectsAt (g : Graph) (apex : Nat) : Bool := !TwoSAT.solve (twoCNF (sparse g apex))
def rejects (g : Graph) : Bool := g.1.any (rejectsAt g)

theorem rejects_at_iff {g : Graph} {apex : Nat} : rejectsAt g apex = true ↔ ¬ Colourable (lift g apex) 2 := by
  have exactChoice : TwoSAT.solve (twoCNF (sparse g apex)) = true ↔ Colourable (lift g apex) 2 :=
    ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right (two_cnf_width _))).trans
      ((two_cnf_exact (sparse_scoped g apex)).trans (sparse_two_exact g apex))
  rw [rejectsAt,Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr exactChoice

theorem rejects_sound {g : Graph} (hit : rejects g = true) : ¬ Colourable g 3 := by
  obtain ⟨a,located,found⟩ := List.any_eq_true.mp hit
  exact fun yes => rejects_at_iff.mp found (lift_colourable (k := 2) (by decide) located yes)

theorem retains_apex_refutation {g : Graph} {apex : Nat} (valid : eligible g apex = true)
    (impossible : ¬ Colourable (reduced g apex) 2) : rejects g = true :=
  List.any_eq_true.mpr ⟨apex,(eligible_iff.mp valid).1,rejects_at_iff.mpr (fun yes => impossible (base_lifts valid yes))⟩

theorem retains_fold_refutation {g : Graph} (hit : solveGraph g = some false) : rejects g = true := by
  unfold solveGraph at hit
  cases found : g.1.find? (eligible g) with
  | none => simp [found] at hit
  | some a =>
    have eligibleA := List.find?_some found
    have no : TwoSAT.solve (twoCNF (reduced g a)) = false := by simpa [found] using hit
    have scope : ∀ e ∈ (reduced g a).2,e.1 ∈ (reduced g a).1 ∧ e.2 ∈ (reduced g a).1 := by
      intro e he
      change e.1 ∈ base g a ∧ e.2 ∈ base g a
      simpa only [inScope,Bool.and_eq_true_iff,List.contains_iff_mem] using (List.mem_filter.mp he).2
    apply retains_apex_refutation eligibleA
    intro witness
    have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨two_cnf_width _, (two_cnf_exact scope).mpr witness⟩
    exact Bool.false_ne_true (no.symm.trans yes)

def attempt (s : Mixed) : Option Bool :=
  match readGraph s with
  | some g => if rejects g then some false else none
  | none => none

theorem attempt_exact {s : Mixed} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  unfold attempt at hit
  cases found : readGraph s with
  | none => simp [found] at hit
  | some g =>
    cases bad : rejects g
    · simp [found,bad] at hit
    · have no : b = false := by simpa [found,bad] using hit.symm
      subst b
      exact iff_of_false Bool.false_ne_true (fun sat => rejects_sound bad ((read_graph_exact found).mp sat))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt (Raw.decode f)).orElse fun _ => ColourApexFold.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact ColourApexFold.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : ColourApexFold.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (ColourApexFold.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.ColourApexFold.ApexLift
