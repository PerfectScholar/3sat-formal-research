import ResidualScopeGuardWitnessPropagationPrivateSplitJointPeel
import ResidualProbeNative

/-! Unit propagation followed by private-variable removal decides every expanding patch. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Unit

open Cslib.Logic.PL
open GuardAnchorChain (Fits)
open NAE (Hypergraph ThreeUniform LargeUnions degree)
open DistinctSupports (support support_mem)

set_option maxHeartbeats 1250000

def augmented (p : GuardAnchorChain.Trial) : CNF Nat := (p.2.map fun l => [l]) ++ p.1
def residual (p : GuardAnchorChain.Trial) : CNF Nat := (augmented p).unitPropagate

def finish (f : CNF Nat) : Option Bool :=
  if [] ∈ f then some false else
  if f.all Peel.rowCheck && (Peel.core f).isEmpty then some true else none

def solve (p : GuardAnchorChain.Trial) : Option Bool := finish (residual p)
def solvePatch (p : (CNF Nat × CNF Nat) × Clause Nat) : Option Bool := solve (gather p.1,p.2)

theorem augmented_exact (p : GuardAnchorChain.Trial) :
    (augmented p).Satisfiable ↔ ∃ a, Fits p.2 a ∧ p.1.eval a = true := by
  simp [CNF.Satisfiable,augmented,CNF.eval_append,CNF.eval_map_eq_true_iff,Fits,Clause.eval_cons,Clause.eval_nil]

private theorem origin (ps : Clause Nat) (f : CNF Nat) {d : Clause Nat} (used : d ∈ f.restrictList ps) :
    ∃ r ∈ f, d.Sublist r ∧ ∀ l, l ∈ d ↔ l ∈ r ∧ l.1 ∉ ps.map Prod.fst := by
  induction ps generalizing f with
  | nil => exact ⟨d,used,List.Sublist.refl _,by simp⟩
  | cons l rest ih =>
    obtain ⟨v,bit⟩ := l
    rw [CNF.restrictList_cons] at used
    obtain ⟨c,hc,sub,exactOld⟩ := ih (f.restrict v bit) used
    obtain ⟨r,hr,survives,rfl⟩ := CNF.mem_restrict.mp hc
    refine ⟨r,hr,sub.trans List.filter_sublist,fun q => ?_⟩
    rw [exactOld,List.mem_filter]
    simp only [List.map_cons,List.mem_cons,decide_eq_true_eq,not_or]
    constructor
    · rintro ⟨⟨hq,neq⟩,later⟩
      have away : q.1 ≠ v := by
        rintro sameName
        obtain ⟨w,s⟩ := q
        change w = v at sameName
        subst w
        cases s <;> cases bit <;> simp_all
      exact ⟨hq,away,later⟩
    · rintro ⟨hq,away,later⟩
      exact ⟨⟨hq,fun same => away (congrArg Prod.fst same)⟩,later⟩

def fromSupports (es : Hypergraph) (s : Finset Nat) (f : CNF Nat) : Prop :=
  ∀ t ∈ patch f, ∃ e ∈ es, t = e \ s

theorem residual_provenance {p : GuardAnchorChain.Trial} {es : Hypergraph} (shape : DistinctThree p.1)
    (covers : Covers p.1 es) (nonemptyRows : [] ∉ residual p) :
    Peel.Good (residual p) ∧ fromSupports es ((augmented p).unitTrail.map Prod.fst).toFinset (residual p) := by
  let ps := (augmented p).unitTrail
  let s := (ps.map Prod.fst).toFinset
  have provenance (d : Clause Nat) (hd : d ∈ residual p) : ∃ r ∈ p.1,
      d.Sublist r ∧ support d = support r \ s := by
    have reduced : d ∈ (augmented p).restrictList ps := by
      rw [← CNF.unitPropagate_eq_restrictList]; exact hd
    obtain ⟨r,hr,sub,related⟩ := origin ps _ reduced
    have len : 2 ≤ d.length := by
      have notOne := CNF.length_ne_one_of_mem_unitPropagate hd
      have notZero : d.length ≠ 0 := fun z => nonemptyRows (List.eq_nil_of_length_eq_zero z ▸ hd)
      omega
    rcases List.mem_append.mp hr with unit | old
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp unit
      have one := sub.length_le
      simp only [List.length_singleton] at one
      omega
    · refine ⟨r,old,sub,?_⟩
      ext v
      simp only [support_mem,Finset.mem_sdiff]
      constructor
      · rintro ⟨l,hl,rfl⟩
        obtain ⟨before,unset⟩ := (related l).mp hl
        exact ⟨⟨l,before,rfl⟩,fun h => unset (List.mem_toFinset.mp h)⟩
      · rintro ⟨⟨l,hl,rfl⟩,off⟩
        exact ⟨l,(related l).mpr ⟨hl,fun h => off (List.mem_toFinset.mpr h)⟩,rfl⟩
  constructor
  · intro d hd
    obtain ⟨r,old,sub,_⟩ := provenance d hd
    have unique := (sub.map Prod.fst).nodup (shape r old).2
    have card : (support d).card = d.length := by simp [support,List.toFinset_card_of_nodup unique]
    have atLeast : 2 ≤ d.length := by
      have notOne : d.length ≠ 1 := CNF.length_ne_one_of_mem_unitPropagate hd
      have notZero : d.length ≠ 0 := fun z => nonemptyRows (List.eq_nil_of_length_eq_zero z ▸ hd)
      omega
    obtain ⟨b,sign⟩ := (covers r old).2
    exact ⟨card.symm ▸ atLeast,b,fun l hl => sign l (sub.subset hl)⟩
  · intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_patch.mp ht
    obtain ⟨r,old,_,projected⟩ := provenance d hd
    exact ⟨support r,(covers r old).1,projected⟩

theorem projected_leaf {f : CNF Nat} {es : Hypergraph} {s : Finset Nat} {cap : Nat}
    (good : Peel.Good f) (originates : fromSupports es s f) (uniform : ThreeUniform es)
    (expands : LargeUnions es cap) (budget : es.card ≤ cap) (live : (patch f).Nonempty) :
    ∃ t ∈ patch f, ∃ v ∈ t, degree (patch f) v = 1 := by
  let os := es.filter fun e => e \ s ∈ patch f
  have sub : os ⊆ es := Finset.filter_subset ..
  have someOrigin : os.Nonempty := by
    obtain ⟨t,ht⟩ := live
    obtain ⟨e,he,eq⟩ := originates t ht
    exact ⟨e,Finset.mem_filter.mpr ⟨he,eq ▸ ht⟩⟩
  have localBound : ∀ e ∈ os, (e ∩ s).card ≤ 1 := by
    intro e he
    obtain ⟨r,hr,eq⟩ := mem_patch.mp (Finset.mem_filter.mp he).2
    have atLeast := (good r hr).1
    rw [eq] at atLeast
    have split := Finset.card_sdiff_add_card_inter e s
    rw [uniform e (sub he)] at split
    omega
  obtain ⟨e,he,v,hv,unset,one⟩ := NAE.leaf_when_one_pin_per_support os s (fun e he => uniform e (sub he))
    (expands os sub someOrigin ((Finset.card_le_card sub).trans budget)) localBound
  refine ⟨e \ s,(Finset.mem_filter.mp he).2,v,Finset.mem_sdiff.mpr ⟨hv,unset⟩,?_⟩
  have unique : (patch f).filter (fun t => v ∈ t) = {e \ s} := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨ht,here⟩
      obtain ⟨q,hq,eq⟩ := originates t ht
      have active : q ∈ os := Finset.mem_filter.mpr ⟨hq,eq ▸ ht⟩
      have same : q = e := by
        by_contra ne
        exact NAE.leaf_occurs_once he hv one q (Finset.mem_erase.mpr ⟨ne,active⟩)
          (Finset.mem_sdiff.mp (eq ▸ here)).1
      exact eq.trans (congrArg (· \ s) same)
    · rintro rfl
      exact ⟨(Finset.mem_filter.mp he).2,Finset.mem_sdiff.mpr ⟨hv,unset⟩⟩
  simp [degree,unique]

theorem expanding_residual_erases {p : GuardAnchorChain.Trial} {es : Hypergraph} {cap : Nat}
    (shape : DistinctThree p.1) (covers : Covers p.1 es) (uniform : ThreeUniform es)
    (expands : LargeUnions es cap) (budget : es.card ≤ cap) (nonemptyRows : [] ∉ residual p) :
    Peel.Good (residual p) ∧ Peel.core (residual p) = [] := by
  obtain ⟨good,origins⟩ := residual_provenance shape covers nonemptyRows
  refine ⟨good,?_⟩
  let c := Peel.core (residual p)
  have sub := (Peel.core_sublist (residual p)).subset
  by_contra remains
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil c remains
  obtain ⟨e,he,v,hv,one⟩ := projected_leaf (f := c) (fun r hr => good r (sub hr))
    (fun t ht => origins t (patch_mono sub ht)) uniform expands budget ⟨support r,mem_patch.mpr ⟨r,hr,rfl⟩⟩
  exact Peel.core_closed _ e he v hv one

theorem finish_exact {f : CNF Nat} {b : Bool} (got : finish f = some b) : b = true ↔ f.Satisfiable := by
  by_cases has : [] ∈ f
  ·
    have eq : false = b := by simpa [finish,has] using got
    subst b
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,ha⟩
      exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp ha [] has)
    simp [no]
  ·
    cases sweep : f.all Peel.rowCheck && (Peel.core f).isEmpty with
    | false => simp [finish,has,sweep] at got
    | true =>
      have eq : true = b := by simpa [finish,has,sweep] using got
      subst b
      obtain ⟨rows,empty⟩ := Bool.and_eq_true_iff.mp sweep
      have good : Peel.Good f := fun r hr => (Peel.rowCheck_exact r).mp (List.all_eq_true.mp rows r hr)
      have gone : Peel.core f = [] := List.isEmpty_iff.mp empty
      have sat := (Peel.core_sat good).mp (gone.symm ▸ (show CNF.Satisfiable ([] : CNF Nat) from ⟨fun _ => false,rfl⟩))
      simp [sat]

theorem solve_exact {p : GuardAnchorChain.Trial} {b : Bool} (got : solve p = some b) :
    b = true ↔ ∃ a, Fits p.2 a ∧ p.1.eval a = true :=
  (finish_exact got).trans ((CNF.satisfiable_unitPropagate_iff _).trans (augmented_exact p))

theorem solvePatch_exact {p : (CNF Nat × CNF Nat) × Clause Nat} {b : Bool} (got : solvePatch p = some b) :
    b = true ↔ ∃ a, Fits p.2 a ∧ (rowsOn p.1.1 (patch p.1.2)).eval a = true := by
  have h := solve_exact (p := (gather p.1,p.2)) got
  rw [show gather p.1 = rowsOn p.1.1 (patch p.1.2) from gather_exact _ _] at h
  exact h

theorem complete {p : GuardAnchorChain.Trial} {es : Hypergraph} {cap : Nat} (shape : DistinctThree p.1)
    (covers : Covers p.1 es) (uniform : ThreeUniform es) (expands : LargeUnions es cap) (budget : es.card ≤ cap) :
    (solve p).isSome = true := by
  by_cases empty : [] ∈ residual p
  · simp [solve,finish,empty]
  · obtain ⟨good,gone⟩ := expanding_residual_erases shape covers uniform expands budget empty
    have rows : (residual p).all Peel.rowCheck = true := List.all_eq_true.mpr fun r hr => (Peel.rowCheck_exact r).mpr (good r hr)
    simp [solve,finish,empty,rows,gone]

theorem solvePatch_complete {f g : CNF Nat} {es : Hypergraph} {cap : Nat} (selected : g ⊆ f)
    (shape : DistinctThree f) (covers : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es cap)
    (limit : (patch g).card ≤ cap) (pins : Clause Nat) : (solvePatch ((f,g),pins)).isSome = true := by
  have into : patch g ⊆ es := by
    intro e used
    obtain ⟨r,hr,rfl⟩ := mem_patch.mp used
    exact (covers r (selected hr)).1
  unfold solvePatch
  rw [gather_exact]
  exact complete (p := (rowsOn f (patch g),pins))
    (fun r hr => shape r (rowsOn_mem.mp hr).1)
    (fun r hr => ⟨(rowsOn_mem.mp hr).2,(covers r (rowsOn_mem.mp hr).1).2⟩)
    (fun e he => uniform e (into he)) (fun t sub live count => expands t (sub.trans into) live count) limit

theorem propagation_complete {p : GuardAnchorChain.Trial} {es : Hypergraph} {cap : Nat} (shape : DistinctThree p.1)
    (covers : Covers p.1 es) (uniform : ThreeUniform es) (expands : LargeUnions es cap) (budget : es.card ≤ cap) :
    [] ∉ residual p ↔ ∃ a, Fits p.2 a ∧ p.1.eval a = true := by
  constructor
  · intro no
    obtain ⟨good,gone⟩ := expanding_residual_erases shape covers uniform expands budget no
    have rows : (residual p).all Peel.rowCheck = true := List.all_eq_true.mpr fun r hr => (Peel.rowCheck_exact r).mpr (good r hr)
    have yes : solve p = some true := by simp [solve,finish,no,rows,gone]
    exact (solve_exact yes).mp rfl
  · intro h
    exact fun bad => CNF.not_satisfiable_of_nil_mem_unitPropagate bad ((augmented_exact p).mpr h)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Unit
