import ResidualAffineDenialOrbitSweep

/-! An affine pivot can exclude an entire family of denials in one orbit member.
The family is identified by affine implication before any pair is formed. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Aligned

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials SAT)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open DenialRank (value_zero)

set_option maxRecDepth 16000
set_option maxHeartbeats 3300000

def entails (base : Equations) (p : Eqn) (d : Equations) : Bool :=
  AffineWidthTwo.implies (base ++ d,p)

theorem entails_exact (base : Equations) (p : Eqn) (d : Equations) :
    entails base p d = true ↔ ∀ a, base.Holds a → d.Holds a → p.Holds a := by
  simp only [entails,AffineWidthTwo.implies_exact,holds_append,and_imp]

def retained (base : Equations) (p : Eqn) (ds : Denials) : Denials :=
  ds.filter fun d => !entails base p d

theorem retained_sublist (base : Equations) (p : Eqn) (ds : Denials) :
    (retained base p ds).Sublist ds := List.filter_sublist

theorem mem_retained {base : Equations} {p : Eqn} {ds : Denials} {d : Equations} :
    d ∈ retained base p ds ↔ d ∈ ds ∧ entails base p d = false := by
  simp [retained]

def ready (base : Equations) (p : Eqn) (ds : Denials) : Bool :=
  direction (base ++ (retained base p ds).flatten) p

theorem ready_mono {base : Equations} {p : Eqn} {ds thin : Denials}
    (inside : thin ⊆ ds) (yes : ready base p ds = true) : ready base p thin = true := by
  obtain ⟨h,quiet,on⟩ := (direction_exact ..).mp yes
  apply (direction_exact ..).mpr
  refine ⟨h,(zeroRows_exact ..).mpr ?_,on⟩
  intro e used
  apply (zeroRows_exact ..).mp quiet e
  rcases List.mem_append.mp used with inBase | inThin
  · exact List.mem_append_left _ inBase
  · obtain ⟨d,held,row⟩ := List.mem_flatten.mp inThin
    obtain ⟨inView,off⟩ := mem_retained.mp held
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨d,mem_retained.mpr ⟨inside inView,off⟩,row⟩)

theorem retained_exact {base : Equations} {p : Eqn} {ds : Denials}
    (yes : ready base p ds = true) : SAT (base,retained base p ds) ↔ SAT (base,ds) := by
  obtain ⟨h,quiet,on⟩ := (direction_exact ..).mp yes
  have rows := (zeroRows_exact ..).mp quiet
  have stillBase : (zeroRows base).Holds h :=
    (zeroRows_exact ..).mpr fun e he => rows e (List.mem_append_left _ he)
  have stillDenial (d : Equations) (hd : d ∈ retained base p ds) : (zeroRows d).Holds h :=
    (zeroRows_exact ..).mpr fun e he =>
      rows e (List.mem_append_right _ (List.mem_flatten.mpr ⟨d,hd,he⟩))
  constructor
  · rintro ⟨a,works,keeps⟩
    have close (x : Assignment) (baseH : base.Holds x) (off : ¬ p.Holds x)
        (keep : ∀ d ∈ retained base p ds, ¬ d.Holds x) : AffineCoverClosure.Holds (base,ds) x := by
      refine ⟨baseH,fun d hd => ?_⟩
      cases marked : entails base p d with
      | false => exact keep d (mem_retained.mpr ⟨hd,marked⟩)
      | true => exact fun model => off ((entails_exact ..).mp marked x baseH model)
    by_cases onBefore : p.Holds a
    · have off : ¬ p.Holds (moved a h) := by
        intro model
        have left := (value_zero ..).mpr model
        have right := (value_zero ..).mpr onBefore
        rw [reading_move,right,on] at left
        contradiction
      exact ⟨moved a h,close _ ((zeroRows_preserve stillBase a).mpr works) off
        (fun d hd => fun hit => keeps d hd ((zeroRows_preserve (stillDenial d hd) a).mp hit))⟩
    · exact ⟨a,close a works onBefore keeps⟩
  · rintro ⟨a,baseH,keeps⟩
    exact ⟨a,baseH,fun d hd => keeps d (mem_retained.mp hd).1⟩

abbrev Plan := Equations × List Eqn
abbrev State := Bool × Denials

def setup (q : Query) : Plan := (q.1,q.2.flatten)

def offer (base : Equations) (ds : Denials) (p : Eqn) : Option Denials :=
  let kept := retained base p ds
  if kept.length < ds.length ∧ ready base p ds = true then some kept else none

theorem offer_shape {base : Equations} {ds out : Denials} {p : Eqn}
    (got : offer base ds p = some out) :
    out = retained base p ds ∧ out.length < ds.length ∧ ready base p ds = true := by
  unfold offer at got
  dsimp only at got
  split at got
  · rename_i spec
    obtain rfl := (Option.some.inj got).symm
    exact ⟨rfl,spec⟩
  · contradiction

def pick (p : Plan) (ds : Denials) : Option Denials :=
  p.2.findSome? (offer p.1 ds)

theorem pick_decreases {p : Plan} {ds out : Denials} (got : pick p ds = some out) :
    out.Sublist ds ∧ out.length < ds.length := by
  obtain ⟨e,_,hit⟩ := List.exists_of_findSome?_eq_some got
  obtain ⟨rfl,short,_⟩ := offer_shape hit
  exact ⟨retained_sublist _ _ _,short⟩

theorem pick_exact {p : Plan} {ds out : Denials} (got : pick p ds = some out) :
    SAT (p.1,out) ↔ SAT (p.1,ds) := by
  obtain ⟨e,_,hit⟩ := List.exists_of_findSome?_eq_some got
  obtain ⟨rfl,_,yes⟩ := offer_shape hit
  exact retained_exact yes

def Closed (p : Plan) (ds : Denials) : Prop :=
  ∀ e ∈ p.2, ready p.1 e ds = true → ∀ d ∈ ds, entails p.1 e d = false

theorem closed_iff (p : Plan) (ds : Denials) : Closed p ds ↔ pick p ds = none := by
  rw [pick,List.findSome?_eq_none_iff]
  constructor
  · intro forever e he
    by_cases active : ready p.1 e ds = true
    · have same : retained p.1 e ds = ds := List.filter_eq_self.mpr fun d hd => by
        simp [forever e he active d hd]
      simp [offer,active,same]
    · simp [offer,active]
  · intro none e he active d hd
    cases hit : entails p.1 e d with
    | false => rfl
    | true =>
      have short : (retained p.1 e ds).length < ds.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨d,hd,by simp [hit]⟩
      have no := none e he
      simp [offer,short,active] at no

theorem pick_preserves_closed {p : Plan} {ds out guard : Denials}
    (closed : Closed p guard) (sub : guard ⊆ ds) (hit : pick p ds = some out) : guard ⊆ out := by
  obtain ⟨e,he,offerHit⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨rfl,_,active⟩ := offer_shape offerHit
  exact fun d hd => mem_retained.mpr ⟨sub hd,closed e he (ready_mono sub active) d hd⟩

def tick (p : Plan) (s : State) : State :=
  if s.1 then s else
  match pick p s.2 with
  | none => (true,s.2)
  | some next => (false,next)

def sweep (p : Plan) (ds : Denials) : State := (tick p)^[ds.length+1] (false,ds)

def reduced (q : Query) : Query := (q.1,(sweep (setup q) q.2).2)

theorem tick_sublist (p : Plan) (s : State) : (tick p s).2.Sublist s.2 := by
  unfold tick
  split
  · exact List.Sublist.refl _
  · split
    · exact List.Sublist.refl _
    · rename_i next hit
      exact (pick_decreases hit).1

theorem tick_exact (p : Plan) (s : State) : SAT (p.1,(tick p s).2) ↔ SAT (p.1,s.2) := by
  unfold tick
  split
  · rfl
  · split
    · rfl
    · rename_i next hit
      exact pick_exact hit

private theorem progress {p : Plan} {s : State} (moving : (tick p s).1 = false) :
    s.1 = false ∧ (tick p s).2.length < s.2.length := by
  cases flag : s.1 with
  | true => simp [tick,flag] at moving
  | false =>
    cases selected : pick p s.2 with
    | none => simp [tick,flag,selected] at moving
    | some out => exact ⟨rfl,by simpa [tick,flag,selected] using (pick_decreases selected).2⟩

private theorem spent (p : Plan) (ds : Denials) (n : Nat)
    (moving : ((tick p)^[n] (false,ds)).1 = false) :
    ((tick p)^[n] (false,ds)).2.length + n ≤ ds.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at moving ⊢
    obtain ⟨prior,short⟩ := progress moving
    have limit := ih prior
    omega

theorem sweep_stops (p : Plan) (ds : Denials) : (sweep p ds).1 = true := by
  by_contra live
  have time := spent p ds (ds.length+1) (Bool.eq_false_iff.mpr live)
  omega

private theorem iter_closed (p : Plan) (ds : Denials) (n : Nat)
    (finished : ((tick p)^[n] (false,ds)).1 = true) : Closed p ((tick p)^[n] (false,ds)).2 := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at finished ⊢
    generalize h : ((tick p)^[n] (false,ds)) = s at *
    cases flag : s.1 with
    | true => simpa only [tick,flag,ite_true] using ih flag
    | false =>
      cases selected : pick p s.2 with
      | none =>
        apply (closed_iff ..).mpr
        simp only [tick,flag,Bool.false_eq_true,ite_false,selected]
      | some out => simp [tick,flag,selected] at finished

theorem sweep_closed (p : Plan) (ds : Denials) : Closed p (sweep p ds).2 :=
  iter_closed p ds _ (sweep_stops p ds)

private theorem iter_exact (p : Plan) (ds : Denials) (n : Nat) :
    SAT (p.1,((tick p)^[n] (false,ds)).2) ↔ SAT (p.1,ds) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_exact p _).trans ih

theorem reduced_exact (q : Query) : SAT (reduced q) ↔ SAT q := iter_exact (setup q) q.2 _

theorem sweep_sublist (p : Plan) (ds : Denials) : (sweep p ds).2.Sublist ds := by
  have bounded (n : Nat) : ((tick p)^[n] (false,ds)).2.Sublist ds := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_sublist p _).trans ih
  exact bounded _

theorem sweep_greatest {p : Plan} {ds guard : Denials} (sub : guard ⊆ ds) (closed : Closed p guard) :
    guard ⊆ (sweep p ds).2 := by
  have keep (n : Nat) : guard ⊆ ((tick p)^[n] (false,ds)).2 := by
    induction n with
    | zero => exact sub
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize eq : (tick p)^[n] (false,ds) = current at *
      unfold tick
      split
      · exact ih
      · split
        · exact ih
        · rename_i next hit
          exact pick_preserves_closed closed ih hit
  exact keep _

theorem sweep_order_independent (base : Equations) (xs ys : List Eqn) (ds : Denials)
    (same : ∀ e, e ∈ xs ↔ e ∈ ys) :
    ∀ d, d ∈ (sweep (base,xs) ds).2 ↔ d ∈ (sweep (base,ys) ds).2 := by
  have carry {u v : List Eqn} {d : Equations} (eq : ∀ e, e ∈ u ↔ e ∈ v)
      (used : d ∈ (sweep (base,u) ds).2) : d ∈ (sweep (base,v) ds).2 := by
    have quiet : Closed (base,v) (sweep (base,u) ds).2 :=
      fun e he => sweep_closed (base,u) ds e ((eq e).mpr he)
    exact sweep_greatest (sweep_sublist (base,u) ds).subset quiet used
  intro d
  exact ⟨carry same,carry (fun e => (same e).symm)⟩

#print axioms entails_exact
#print axioms ready_mono
#print axioms retained_exact
#print axioms pick_decreases
#print axioms closed_iff
#print axioms sweep_stops
#print axioms sweep_closed
#print axioms reduced_exact
#print axioms sweep_greatest
#print axioms sweep_order_independent

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Aligned
