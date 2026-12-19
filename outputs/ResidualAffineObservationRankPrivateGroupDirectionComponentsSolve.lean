import ResidualAffineObservationRankPrivateGroupDirectionComponents

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Components

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable)
open AffineRelativeBasis (holds_append)
open PrivateGroupMass (locked locked_exact remainder mem_remainder dropGroup)
open Phases (Input)
open TwoTerminal (mem_local)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

abbrev Entry := Clause Nat × List Nat
abbrev Table := List Entry

def tagged (p : Input) : Table :=
  let t := readTable p
  p.2.map fun c => (c,footprint t c)

def skeleton (t : Table) : CNF Nat := t.map fun r => Joint.tag r.2

def groups (t : Table) : List (List Nat) := Joint.groups ([],skeleton t)

def belongs (B scope : List Nat) : Bool :=
  if B.isEmpty then scope.isEmpty else scope.any B.contains

def selectPart (t : Table) (B : List Nat) : CNF Nat :=
  (t.filter fun r => belongs B r.2).map Prod.fst

def parts (p : Input) : List (CNF Nat) :=
  let t := tagged p
  ([] :: groups t).map (selectPart t)

private theorem local_mem {p : Input} {B : List Nat} {c : Clause Nat} :
    c ∈ selectPart (tagged p) B ↔ c ∈ p.2 ∧ belongs B (footprint (readTable p) c) = true := by
  constructor
  · intro used
    obtain ⟨r,hr,equal⟩ := List.mem_map.mp used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    subst c
    exact ⟨hq,(List.mem_filter.mp hr).2⟩
  · rintro ⟨hc,check⟩
    exact List.mem_map.mpr ⟨(c,footprint (readTable p) c),
      List.mem_filter.mpr ⟨List.mem_map_of_mem hc,check⟩,rfl⟩

private theorem tagged_scope {p : Input} {c : Clause Nat} (hc : c ∈ p.2) :
    Joint.tag (footprint (readTable p) c) ∈ skeleton (tagged p) :=
  List.mem_map_of_mem (List.mem_map_of_mem hc)

theorem each_clause {p : Input} {c : Clause Nat} (hc : c ∈ p.2) :
    ∃ B ∈ ([] :: groups (tagged p)), c ∈ selectPart (tagged p) B := by
  let ns := footprint (readTable p) c
  cases h : ns with
  | nil =>
    exact ⟨[],List.mem_cons_self,local_mem.mpr ⟨hc,by simp [belongs,show footprint (readTable p) c = [] from h]⟩⟩
  | cons v tail =>
    have used : v ∈ ns := h ▸ List.mem_cons_self
    have here : (v,true) ∈ Joint.tag ns := List.mem_map_of_mem used
    have inside : v ∈ (Joint.scaffold ([],skeleton (tagged p))).vars := CNF.mem_vars.mpr
      ⟨_,List.mem_append_left _ (tagged_scope hc),true,here⟩
    obtain ⟨B,hB,hv⟩ := Joint.groups_cover ([],skeleton (tagged p)) inside
    cases shape : B with
    | nil => simp [shape] at hv
    | cons head rest =>
      refine ⟨B,List.mem_cons_of_mem _ hB,local_mem.mpr ⟨hc,?_⟩⟩
      simp only [belongs,shape,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      exact List.any_eq_true.mpr ⟨v,used,List.contains_iff_mem.mpr (shape ▸ hv)⟩

theorem local_footprint {p : Input} {B : List Nat}
    (chosen : B ∈ ([] :: groups (tagged p))) {c : Clause Nat} (used : c ∈ selectPart (tagged p) B) :
    footprint (readTable p) c ⊆ B := by
  obtain ⟨hc,test⟩ := local_mem.mp used
  intro v hv
  cases h : B with
  | nil =>
    have no : footprint (readTable p) c = [] := List.isEmpty_iff.mp (by simpa [belongs,h] using test)
    simp [no] at hv
  | cons j tail =>
    have member : B ∈ groups (tagged p) := (List.mem_cons.mp chosen).resolve_left (by simp [h])
    have any : (footprint (readTable p) c).any B.contains = true := by
      simpa [belongs,h] using test
    obtain ⟨u,hu,hB⟩ := List.any_eq_true.mp any
    have inB := List.contains_iff_mem.mp hB
    have taken : Joint.tag (footprint (readTable p) c) ∈
        TwoTerminal.localRows (Joint.scaffold ([],skeleton (tagged p))) B :=
      mem_local.mpr ⟨List.mem_append_left _ (tagged_scope hc),(u,true),List.mem_map_of_mem hu,inB⟩
    have inside : v ∈ B := ClosedComponentSqueeze.components_closed member taken (List.mem_map_of_mem hv)
    exact h ▸ inside

private theorem direction_clause_eq {p : Input} {a d e : Assignment} {c : Clause Nat}
    (hc : c ∈ p.2) (hd : (frame p).1.1.Holds d) (he : (frame p).1.1.Holds e)
    (same : ∀ i ∈ footprint (readTable p) c, d i = e i) :
    c.eval (FlipNormalization.xor a d) = c.eval (FlipNormalization.xor a e) := by
  apply Clause.eval_congr
  intro l hl
  have used : l.1 ∈ p.2.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)
  have bit := determines_read hd he used
    (fun i hi => same i (List.mem_flatMap.mpr ⟨l,hl,hi⟩))
  simp [FlipNormalization.xor,bit]

private theorem xor_cancel (a b : Assignment) :
    FlipNormalization.xor a (FlipNormalization.xor a b) = b := by
  funext v
  change (a v ^^ (a v ^^ b v)) = b v
  cases a v <;> cases b v <;> rfl

private def atGroup (p : Input) (B : List Nat) : Input := (p.1,selectPart (tagged p) B)

theorem local_rank_le {p : Input} {B : List Nat} (chosen : B ∈ ([] :: groups (tagged p))) :
    (frame (atGroup p B)).2.length ≤ B.length := by
  apply cutBasis_minimal (direction_live p)
  intro x y hx hy same v used
  obtain ⟨c,hc,sign,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  have inBody := (local_mem.mp hc).1
  have parent : v ∈ p.2.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,inBody,sign,lit⟩)
  exact determines_read hx hy parent fun i hi => same i
    (local_footprint chosen hc (List.mem_flatMap.mpr ⟨(v,sign),lit,hi⟩))

/-- The same exterior reading can be repaired in all clauses iff it can
be repaired in each private component. The witnesses are glued on basis reads. -/
theorem fibre_exact {p : Input} {a : Assignment} (base : p.1.1.Holds a) :
    Satisfiable (locked p.1.1 p.1.2 a,p.2) ↔
      ∀ g ∈ parts p, Satisfiable (locked p.1.1 p.1.2 a,g) := by
  constructor
  · rintro ⟨b,hb,yes⟩ g hg
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hg
    exact ⟨b,hb,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp yes c (local_mem.mp hc).1⟩
  · intro partsLive
    classical
    let t := tagged p
    have one (B : List Nat) (inside : B ∈ ([] :: groups t)) :
        ∃ d : Assignment, (frame p).1.1.Holds d ∧
          (selectPart t B).eval (FlipNormalization.xor a d) = true := by
      obtain ⟨b,hb,yes⟩ := partsLive _ (List.mem_map_of_mem inside)
      obtain ⟨face,same⟩ := (locked_exact ..).mp hb
      exact ⟨FlipNormalization.xor a b,difference_direction base face same,by rw [xor_cancel]; exact yes⟩
    let dFor (B : List Nat) := if h : B ∈ ([] :: groups t) then Classical.choose (one B h) else fun _ => false
    have works (B : List Nat) (h : B ∈ ([] :: groups t)) :
        (frame p).1.1.Holds (dFor B) ∧ (selectPart t B).eval (FlipNormalization.xor a (dFor B)) = true := by
      simpa only [dFor,dite_eq_left h] using Classical.choose_spec (one B h)
    let want : Assignment := fun i =>
      if seen : ∃ B ∈ groups t, i ∈ B then dFor (Classical.choose seen) i else false
    obtain ⟨d,hd,agrees⟩ := cutBasis_realizes (direction_live p) p.2.distinctVars want
    have shifted := add_direction base hd
    refine ⟨_,(locked_exact ..).mpr shifted,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨B,hB,assigned⟩ := each_clause hc
    have same : ∀ i ∈ footprint (readTable p) c, d i = dFor B i := by
      intro i hi
      have here := local_footprint hB assigned hi
      have listed : B ∈ groups t := (List.mem_cons.mp hB).resolve_left fun e => by simp [e] at here
      have there : ∃ C ∈ groups t, i ∈ C := ⟨B,listed,here⟩
      have pick := Classical.choose_spec there
      have equal : Classical.choose there = B := overlapping_components pick.1 listed pick.2 here
      have choice := agrees i (footprint_within p hc hi)
      simpa only [want,dite_eq_left there,equal] using choice
    exact (direction_clause_eq hc hd (works B hB).1 same).trans
      ((CNF.eval_eq_true_iff ..).mp (works B hB).2 c assigned)

def decideBlock (cap : Nat) (p : Input) : Option Bool :=
  Separator.somePhase ((parts p).map fun g => PrivateRank.decideBlock cap (p.1,g))

theorem decideBlock_exact {cap : Nat} {p : Input} {b : Bool} (answer : decideBlock cap p = some b) :
    b = true ↔ ∃ a : Assignment, p.1.1.Holds a ∧ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  let rs := (parts p).map fun g => PrivateRank.decideBlock cap (p.1,g)
  by_cases hit : rs.any (· == some true) = true
  · have eq : true = b := by simpa [decideBlock,Separator.somePhase,rs,hit] using answer
    subst b
    obtain ⟨_,used,value⟩ := List.any_eq_true.mp hit
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp used
    have found : PrivateRank.decideBlock cap (p.1,g) = some true := beq_iff_eq.mp value
    obtain ⟨a,ha,no⟩ := (PrivateRank.decideBlock_exact found).mp rfl
    exact ⟨fun _ => ⟨a,ha,fun sat => no ((fibre_exact (p := p) ha).mp sat g hg)⟩,fun _ => rfl⟩
  · by_cases done : rs.all (· == some false) = true
    · have eq : false = b := by simpa [decideBlock,Separator.somePhase,rs,hit,done] using answer
      subst b
      refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
      rintro ⟨a,ha,blocked⟩
      apply False.elim
      apply blocked ((fibre_exact ha).mpr ?_)
      intro g hg
      have found : PrivateRank.decideBlock cap (p.1,g) = some false :=
        beq_iff_eq.mp (List.all_eq_true.mp done _ (List.mem_map_of_mem hg))
      by_contra dead
      exact Bool.false_ne_true ((PrivateRank.decideBlock_exact found).mpr ⟨a,ha,dead⟩)
    · simp [decideBlock,Separator.somePhase,rs,hit,done] at answer

theorem decideBlock_available {cap : Nat} {p : Input}
    (fits : ∀ B ∈ ([] :: groups (tagged p)), B.length ≤ cap) : (decideBlock cap p).isSome = true := by
  let rs := (parts p).map fun g => PrivateRank.decideBlock cap (p.1,g)
  have every (r : Option Bool) (hr : r ∈ rs) : r.isSome = true := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hg
    exact (PrivateRank.decideBlock_total cap _).mpr ((local_rank_le hB).trans (fits B hB))
  by_cases yes : rs.any (· == some true) = true
  · simp [decideBlock,Separator.somePhase,rs,yes]
  · have all : rs.all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      cases r with
      | none => have dead := every none hr; simp at dead
      | some b =>
        cases b
        · rfl
        · exact (yes (List.any_eq_true.mpr ⟨_,hr,rfl⟩)).elim
    simp [decideBlock,Separator.somePhase,rs,yes,all]

def eligible (cap : Nat) (q : Query) (g : CNF Nat) : Bool :=
  decideBlock cap ((q.1,(remainder q.2 g).distinctVars),g) == some false

theorem eligible_lifts {cap : Nat} {q : Query} {g : CNF Nat} (hit : eligible cap q g = true)
    {a : Assignment} (base : q.1.Holds a) :
    Satisfiable (locked q.1 (remainder q.2 g).distinctVars a,g) := by
  have found : decideBlock cap ((q.1,(remainder q.2 g).distinctVars),g) = some false :=
    beq_iff_eq.mp hit
  by_contra blocked
  exact Bool.false_ne_true ((decideBlock_exact found).mpr ⟨a,base,blocked⟩)

theorem drop_exact {cap : Nat} {q : Query} {g : CNF Nat} (hit : eligible cap q g = true) :
    Satisfiable (dropGroup q g) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,old⟩
    obtain ⟨b,hb,group⟩ := eligible_lifts hit ha
    obtain ⟨base,same⟩ := (locked_exact ..).mp hb
    refine ⟨b,base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    by_cases inside : c ∈ g
    · exact (CNF.eval_eq_true_iff ..).mp group c inside
    · have keep := mem_remainder.mpr ⟨hc,inside⟩
      have values : c.eval b = c.eval a := Clause.eval_congr fun l hl =>
        same l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,keep,l.2,hl⟩))
      exact values.trans ((CNF.eval_eq_true_iff ..).mp old _ keep)
  · rintro ⟨a,ha,body⟩
    exact ⟨a,ha,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp body c (mem_remainder.mp hc).1⟩

def offer (cap : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  if eligible cap q g then some (dropGroup q g) else none

theorem offer_exact {cap : Nat} {q t : Query} {g : CNF Nat} (hit : offer cap q g = some t) :
    Satisfiable t ↔ Satisfiable q := by
  by_cases yes : eligible cap q g = true
  · have equal : dropGroup q g = t := by simpa [offer,yes] using hit
    exact equal ▸ drop_exact yes
  · simp [offer,yes] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Components

