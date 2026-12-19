import ResidualChoiceTernaryTable
import ResidualScopeConsistency
import ResidualPhaseChoiceTwoSupport

/-! Store ternary compatibility on all row triples. Before overlap closure,
check every entry against each remaining row on its own. This keeps the
anchor-dependent exclusions witnessed by that row. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.TripleExtension

open Cslib.Logic.PL
open Ternary (Boundary Entry entries entries_iff)
open SameScopeTrim (Table value)
open ScopeConsistency (Tables Word)
open BinaryAffine (Lit)
open ChoiceHelly (coherent)

set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

def name (a : Choice) : Nat := Nat.pair a.1 (Nat.pair a.2.1 a.2.2.toNat)

theorem name_injective : Function.Injective name := by
  rintro ⟨i,x,b⟩ ⟨j,y,c⟩ h
  obtain ⟨rfl,rest⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨rfl,sign⟩ := Nat.pair_eq_pair.mp rest
  cases b <;> cases c <;> simp_all

def scopes (ds : List Domain) : List Boundary :=
  ds.flatMap fun p => ds.flatMap fun q =>
    (ds.filter fun r => decide (p.2 ≤ q.2) && decide (q.2 ≤ r.2)).map (p,q,·)

def names (p : Boundary) : List Nat := (options [p.1,p.2.1,p.2.2]).map name

def selected (t : Entry) (v : Nat) : Bool :=
  (v == name t.1) || (v == name t.2.1) || (v == name t.2.2)

def word (ns : List Nat) (t : Entry) : Word := ns.map (selected t)

def internal (rel : Relation) (t : Entry) : Bool :=
  coherent rel t.1 t.2.1 && coherent rel t.1 t.2.2 && coherent rel t.2.1 t.2.2

def fitsRow (rel : Relation) (t : Entry) (d : Domain) : Bool :=
  d.1.any fun x => coherent rel (offer d x) t.1 &&
    coherent rel (offer d x) t.2.1 && coherent rel (offer d x) t.2.2

def keeps (s : State) (check : Bool) (t : Entry) : Bool :=
  internal s.2 t && (!check || s.1.all (fitsRow s.2 t))

def table (s : State) (check : Bool) (p : Boundary) : Table :=
  let ns := names p
  (ns,((entries p).filter (keeps s check)).map (word ns))

def tables (s : State) (check : Bool) : Tables :=
  (scopes s.1).map (table s check)

def refutes (s : State) : Bool := ScopeConsistency.emptyTable (ScopeConsistency.close (tables s true))

def follow (s : State) : Option Bool :=
  if refutes s then some true else decideResidual (TwoSupport.sweep s)

def run (table rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked table [] then some true else follow (start table rows)

theorem scopes_exact {ds : List Domain} {p q r : Domain} :
    (p,q,r) ∈ scopes ds ↔ p ∈ ds ∧ q ∈ ds ∧ r ∈ ds ∧ p.2 ≤ q.2 ∧ q.2 ≤ r.2 := by
  constructor
  · intro h
    obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp rest
    obtain ⟨rfl,coords⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj coords
    simpa only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] using
      And.intro ha (And.intro hb (List.mem_filter.mp hc))
  · rintro ⟨hp,hq,hr,leP,leQ⟩
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr
      ⟨r,List.mem_filter.mpr ⟨hr,Bool.and_eq_true_iff.mpr ⟨decide_eq_true leP,decide_eq_true leQ⟩⟩,rfl⟩⟩⟩

private theorem packed_count {α : Type} (ds : List Domain) (k : Nat) {f : Domain → List α}
    (sizes : ∀ d ∈ ds, (f d).length ≤ d.1.length * k) :
    (ds.flatMap f).length ≤ (options ds).length * k := by
  induction ds with
  | nil => simp [options]
  | cons d ds ih =>
    have first := sizes d List.mem_cons_self
    have rest := ih (fun p hp => sizes p (List.mem_cons_of_mem _ hp))
    change ((d :: ds).flatMap f).length ≤ ((d.1.map (offer d)) ++ options ds).length * k
    simpa only [List.flatMap_cons,List.length_append,List.length_map,Nat.add_mul] using Nat.add_le_add first rest

theorem mass_bound (s : State) (check : Bool) :
    ScopeConsistency.mass (tables s check) ≤ (options s.1).length ^ 3 := by
  let ds := s.1
  let n := (options ds).length
  let full : List Boundary := ds.flatMap fun p => ds.flatMap fun q => ds.map (p,q,·)
  have sub : (scopes ds).Sublist full := by
    apply List.Sublist.flatMap_right
    intro p _
    apply List.Sublist.flatMap_right
    intro q _
    exact List.filter_sublist.map _
  have small {ts : List Boundary} :
      (ts.flatMap fun p => (table s check p).2).length ≤ (ts.flatMap entries).length := by
    induction ts with
    | nil => exact le_rfl
    | cons p ts ih =>
      simp only [List.flatMap_cons,List.length_append]
      exact Nat.add_le_add (by simpa [table] using (List.length_filter_le (p := keeps s check) (l := entries p))) ih
  have inner (p q : Domain) : (ds.flatMap fun r => entries (p,q,r)).length ≤ q.1.length * (p.1.length * n) := by
    calc
      _ ≤ n * (p.1.length * q.1.length) :=
        packed_count ds _ (fun r _ => by
          rw [Ternary.entries_count]
          change p.1.length * q.1.length * r.1.length ≤ r.1.length * (p.1.length * q.1.length)
          exact le_of_eq (by ac_rfl))
      _ = q.1.length * (p.1.length * n) := by ac_rfl
  have middle (p : Domain) :
      (ds.flatMap fun q => ds.flatMap fun r => entries (p,q,r)).length ≤ p.1.length * (n*n) := by
    calc
      _ ≤ n * (p.1.length * n) := packed_count ds _ (fun q _ => inner p q)
      _ = p.1.length * (n*n) := by ac_rfl
  have count : (full.flatMap entries).length ≤ n ^ 3 := by
    have total : (ds.flatMap fun p => ds.flatMap fun q => ds.flatMap fun r => entries (p,q,r)).length ≤ n * (n*n) :=
      packed_count ds _ (fun p _ => middle p)
    simpa only [full,List.flatMap_assoc,List.flatMap_map,Function.comp_def,pow_succ,pow_zero,one_mul,Nat.mul_assoc] using total
  have first : ScopeConsistency.mass (tables s check) ≤ ((scopes ds).flatMap entries).length := by
    simpa only [ScopeConsistency.mass,tables,List.flatMap_map,Function.comp_def] using
      (small (ts := scopes ds))
  exact first.trans ((sub.flatMap entries).length_le.trans count)

theorem value_word {ns : List Nat} {t : Entry} {v : Nat} (visible : v ∈ ns) :
    value ns (word ns t) v = selected t v := by
  unfold value word
  rw [List.getElem?_map,List.getElem?_idxOf visible]
  rfl

theorem row_test_is_anchor_extension (rel : Relation) (r : Domain) (t : Entry)
    (a : r.2 ≠ t.1.1) (b : r.2 ≠ t.2.1.1) (c : r.2 ≠ t.2.2.1) :
    fitsRow rel t r = TwoSupport.hasExtension rel r t.1 t.2 := by
  apply Bool.eq_iff_iff.mpr
  simp [fitsRow,TwoSupport.hasExtension,TwoSupport.pool_exact,TwoSupport.fits,
    coherent,offer,List.any_eq_true,a,b,c,and_assoc]

private theorem selected_exact {t : Entry} {a : Choice} :
    selected t (name a) = true ↔ a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 := by
  simp only [selected,Bool.or_eq_true,beq_iff_eq,name_injective.eq_iff,or_assoc]

private theorem visible {p : Boundary} {d : Domain} (used : d ∈ [p.1,p.2.1,p.2.2])
    {x : Lit} (live : x ∈ d.1) : name (offer d x) ∈ names p :=
  List.mem_map_of_mem (offer_mem used live)

private theorem coherent_same {rel : Relation} {a b : Choice} (same : a.1 = b.1)
    (fits : coherent rel a b = true) : a.2 = b.2 := by simpa [coherent,same] using fits

private theorem coherent_diff {rel : Relation} {a b : Choice} (diff : a.1 ≠ b.1)
    (fits : coherent rel a b = true) : allowed rel a b = true := by simpa [coherent,diff] using fits

private theorem read_entry {s : State} {check : Bool} {p : Boundary} {a : Nat → Bool}
    (read : ScopeConsistency.Reads (table s check p) a) :
    ∃ x ∈ p.1.1, ∃ y ∈ p.2.1.1, ∃ z ∈ p.2.2.1,
      let t : Entry := (offer p.1 x,offer p.2.1 y,offer p.2.2 z)
      internal s.2 t = true ∧ ∀ v ∈ names p, selected t v = a v := by
  obtain ⟨w,used,readAt⟩ := read
  obtain ⟨t,valid,rfl⟩ := List.mem_map.mp used
  obtain ⟨entry,kept⟩ := List.mem_filter.mp valid
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := entries_iff.mp entry
  exact ⟨x,hx,y,hy,z,hz,(Bool.and_eq_true_iff.mp kept).1,
    fun v hv => (value_word hv).symm.trans (readAt v hv)⟩

theorem tables_exact {s : State} (unique : Unique s) (check : Bool) :
    (∃ a, ScopeConsistency.Models (tables s check) a) ↔ Model s := by
  constructor
  · rintro ⟨a,model⟩
    have reads {p q r : Domain} (used : (p,q,r) ∈ scopes s.1) :
        ScopeConsistency.Reads (table s check (p,q,r)) a := model _ (List.mem_map_of_mem used)
    have diagonal (d : Domain) (hd : d ∈ s.1) :
        ∃ x ∈ d.1, ∀ z ∈ d.1, a (name (offer d z)) = (z == x) := by
      obtain ⟨x,hx,y,_,z,_,good,read⟩ := read_entry
        (reads (scopes_exact.mpr ⟨hd,hd,hd,le_rfl,le_rfl⟩))
      obtain ⟨⟨xy,xz⟩,_⟩ := Bool.and_eq_true_iff.mp good |>.imp Bool.and_eq_true_iff.mp id
      have ey : x = y := coherent_same (a := offer d x) (b := offer d y) rfl xy
      have ez : x = z := coherent_same (a := offer d x) (b := offer d z) rfl xz
      subst y
      subst z
      refine ⟨x,hx,fun l used => ?_⟩
      have inside : name (offer d l) ∈ names (d,d,d) := visible (by simp) used
      rw [← read _ inside]
      change selected (offer d x,offer d x,offer d x) (name (offer d l)) = (l == x)
      apply Bool.eq_iff_iff.mpr
      simp [selected_exact,offer]
    have chooseAt (i : Nat) : ∃ x : Lit, ∀ d ∈ s.1, d.2 = i →
        x ∈ d.1 ∧ ∀ l ∈ d.1, a (name (offer d l)) = (l == x) := by
      by_cases found : ∃ d ∈ s.1, d.2 = i
      · obtain ⟨p,hp,id⟩ := found
        obtain ⟨x,hx,actual⟩ := diagonal p hp
        exact ⟨x,fun d hd equal => (eq_of_id unique hp hd (id.trans equal.symm)) ▸ ⟨hx,actual⟩⟩
      · exact ⟨(0,false),fun d hd same => (found ⟨d,hd,same⟩).elim⟩
    choose w readsAt using chooseAt
    have edge {p q : Domain} (hp : p ∈ s.1) (hq : q ∈ s.1) (differ : p.2 ≠ q.2)
        (ordered : p.2 ≤ q.2) :
        allowed s.2 (offer p (w p.2)) (offer q (w q.2)) = true := by
      obtain ⟨x,hx,y,hy,z,_,good,read⟩ := read_entry
        (reads (scopes_exact.mpr ⟨hp,hq,hq,ordered,le_rfl⟩))
      have left := readsAt p.2 p hp rfl
      have right := readsAt q.2 q hq rfl
      have atX := read _ (visible (p := (p,q,q)) (by simp) hx)
      have atY := read _ (visible (p := (p,q,q)) (by simp) hy)
      have eqX : x = w p.2 := beq_iff_eq.mp
        ((left.2 x hx).symm.trans (atX.symm.trans (selected_exact.mpr (Or.inl rfl))))
      have eqY : y = w q.2 := beq_iff_eq.mp
        ((right.2 y hy).symm.trans (atY.symm.trans (selected_exact.mpr (Or.inr (Or.inl rfl)))))
      rw [← eqX,← eqY]
      exact coherent_diff differ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
    refine ⟨w,fun d hd => (readsAt d.2 d hd rfl).1,?_⟩
    intro p hp q hq diff
    rcases Nat.le_total p.2 q.2 with ordered | ordered
    · exact edge hp hq diff ordered
    · rw [allowed_symm]
      exact edge hq hp diff.symm ordered
  · rintro ⟨w,domains,edges⟩
    let assign (i : Nat) := i == name ((Nat.unpair i).1,w (Nat.unpair i).1)
    have agrees (p q : Domain) (hp : p ∈ s.1) (hq : q ∈ s.1) :
        coherent s.2 (offer p (w p.2)) (offer q (w q.2)) = true := by
      by_cases eq : p.2 = q.2
      · simp [coherent,offer,eq]
      · simpa [coherent,offer,eq] using edges p hp q hq eq
    refine ⟨assign,?_⟩
    intro u used
    obtain ⟨⟨p,q,r⟩,h,rfl⟩ := List.mem_map.mp used
    obtain ⟨hp,hq,hr,_,_⟩ := scopes_exact.mp h
    let t : Entry := (offer p (w p.2),offer q (w q.2),offer r (w r.2))
    have inEntries : t ∈ entries (p,q,r) :=
      entries_iff.mpr ⟨_,domains p hp,_,domains q hq,_,domains r hr,rfl⟩
    have localFit : internal s.2 t = true := by
      simp [internal,t,agrees p q hp hq,agrees p r hp hr,agrees q r hq hr]
    have everyRow : s.1.all (fitsRow s.2 t) = true := by
      apply List.all_eq_true.mpr
      intro d hd
      exact List.any_eq_true.mpr ⟨w d.2,domains d hd,by
        simp [t,agrees d p hd hp,agrees d q hd hq,agrees d r hd hr]⟩
    have retained : keeps s check t = true := by simp [keeps,localFit,everyRow]
    refine ⟨word (names (p,q,r)) t,List.mem_map_of_mem (List.mem_filter.mpr ⟨inEntries,retained⟩),?_⟩
    intro v hv
    change v ∈ names (p,q,r) at hv
    change value (names (p,q,r)) (word (names (p,q,r)) t) v = assign v
    rw [value_word hv]
    obtain ⟨c,listed,rfl⟩ := List.mem_map.mp hv
    obtain ⟨d,inside,found⟩ := List.mem_flatMap.mp listed
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
    have read : assign (name (offer d x)) = true ↔ x = w d.2 := by
      have id : (Nat.unpair (name (offer d x))).1 = d.2 := by simp [name,offer]
      unfold assign
      rw [id]
      simp [name_injective.eq_iff,offer]
    apply Bool.eq_iff_iff.mpr
    rw [read,selected_exact]
    constructor
    · rintro (same | same | same)
      all_goals
        have ids := congrArg Prod.fst same
        exact (congrArg Prod.snd same).trans (congrArg w ids.symm)
    · intro eq
      rw [eq]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

theorem refutes_sound {s : State} (unique : Unique s) (hit : refutes s = true) : ¬ Model s := by
  intro model
  obtain ⟨a,kept⟩ := (tables_exact unique true).mpr model
  exact ScopeConsistency.empty_rejects hit a ((ScopeConsistency.models_close ..).mpr kept)

theorem follow_exact {s : State} (unique : Unique s) {b : Bool}
    (hit : follow s = some b) : b = true ↔ ¬ Model s := by
  unfold follow at hit
  split at hit
  · exact iff_of_true (Option.some.inj hit).symm (refutes_sound unique (by assumption))
  · exact (residual_exact hit).trans (not_congr (TwoSupport.sweep_exact unique))

theorem run_exact {base : CNF Nat} (width : ∀ r ∈ base,r.length ≤ 2)
    {ns : Clause Nat} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped ns rows) {b : Bool}
    (hit : run (BinaryAffine.summary base ns) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base ns
  have no := BinaryAffine.summary_blocks_iff width (names := ns) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff width (names := ns) (pins := []) (by simp)
  by_cases blocked : BinaryAffine.blocked table [] = true
  · have eq : b = true := by simpa [run,table,blocked] using hit.symm
    have unsat : ¬ ChoiceLeaf.Models base rows := fun ⟨a,core,_⟩ =>
      no.mp blocked ⟨a,core,by simp [BoundaryStates.Fits]⟩
    exact ⟨fun _ => unsat,fun _ => eq⟩
  · obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blocked)
    have done : follow (start table rows) = some b := by
      change (if BinaryAffine.blocked table [] then some true else follow (start table rows)) = some b at hit
      rwa [ite_eq_right blocked] at hit
    exact (follow_exact (start_unique table rows) done).trans (not_congr (start_exact width ⟨a,core⟩ scope))

end CanonicalResidual.ProjectionWidth.ChoicePair.TripleExtension
