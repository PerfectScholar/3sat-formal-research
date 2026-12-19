import ResidualAffinePrivateDenialPair

namespace CanonicalResidual.AffinePrivateDenialPair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineDenialHullFeedback (Agenda Denials Models)
open scoped List

set_option maxRecDepth 20500
set_option maxHeartbeats 4600000

abbrev Fits (ns : List Nat) (ds : Denials) := ∀ d ∈ ds,AffineRows.Board ns d

def touches (v : Nat) (ds : Denials) : Denials := ds.filter (hit v)

def parked (v : Nat) (ds : Denials) : Denials := ds.filter (fun d => !hit v d)

def offer (ns fixed : List Nat) (ds : Denials) (v : Nat) : Option Denials :=
  if fixed.contains v then none else
    let rest := parked v ds
    match touches v ds with
    | [_] => some rest
    | [d,e] =>
      match pivot v d,pivot v e with
      | some p,some q => some (merge ns v d e p q :: rest)
      | _,_ => none
    | _ => none

private theorem offer_shape {ns fixed : List Nat} {ds out : Denials} {v : Nat}
    (found : offer ns fixed ds v = some out) :
    v ∉ fixed ∧
      ((∃ d,touches v ds = [d] ∧ out = parked v ds) ∨
       ∃ d e p q,touches v ds = [d,e] ∧ pivot v d = some p ∧ pivot v e = some q ∧
         out = merge ns v d e p q :: parked v ds) := by
  unfold offer at found
  split at found
  · cases found
  · rename_i free
    refine ⟨fun used => free (List.contains_iff_mem.mpr used),?_⟩
    dsimp only at found
    split at found
    next d h => exact .inl ⟨d,h,(Option.some.inj found).symm⟩
    next d e h =>
      cases pd : pivot v d <;> cases pe : pivot v e <;> simp [pd,pe] at found
      exact .inr ⟨d,e,_,_,h,pd,pe,found.symm⟩
    next => cases found

private theorem touched_mem {v : Nat} {ds : Denials} {d : XORSAT.System} (used : d ∈ touches v ds) :
    d ∈ ds ∧ hit v d = true := List.mem_filter.mp used

private theorem parked_mem {v : Nat} {ds : Denials} {d : XORSAT.System} (used : d ∈ parked v ds) :
    d ∈ ds ∧ hit v d = false := by
  obtain ⟨seen,quiet⟩ := List.mem_filter.mp used
  exact ⟨seen,by simpa only [Bool.not_eq_true'] using quiet⟩

private theorem decline_single {ns : List Nat} {d : XORSAT.System} {v : Nat}
    (names : ns.Nodup) (inside : AffineRows.Board ns d) (on : hit v d = true) (a : Nat → Bool) :
    ∃ b : Bool, ¬ d.Holds (Function.update a v b) := by
  obtain ⟨p,known⟩ := Option.isSome_iff_exists.mp on
  refine ⟨!(forbidden v a p),?_⟩
  intro denied
  have both := (fibre names inside known a _).mp denied
  cases value : forbidden v a p <;> simp [value] at both

private theorem avoids_partition (ds : Denials) (v : Nat) (a : Nat → Bool) :
    (∀ d ∈ ds, ¬ d.Holds a) ↔
      (∀ d ∈ touches v ds, ¬ d.Holds a) ∧ (∀ d ∈ parked v ds, ¬ d.Holds a) := by
  constructor
  · intro all
    exact ⟨fun _ used => all _ (touched_mem used).1,fun _ used => all _ (parked_mem used).1⟩
  · rintro ⟨selected,rest⟩ d hd
    cases found : hit v d
    · exact rest d (List.mem_filter.mpr ⟨hd,by simp [found]⟩)
    · exact selected d (List.mem_filter.mpr ⟨hd,found⟩)

private theorem parked_update (ds : Denials) (v : Nat) (a : Nat → Bool) (b : Bool) :
    (∀ d ∈ parked v ds, ¬ d.Holds (Function.update a v b)) ↔ ∀ d ∈ parked v ds, ¬ d.Holds a := by
  exact forall_congr' fun d => forall_congr' fun used =>
    not_congr (system_update (miss_free (parked_mem used).2) a b)

theorem offer_lifts {ns fixed : List Nat} {ds out : Denials} {v : Nat}
    (names : ns.Nodup) (fit : Fits ns ds) (found : offer ns fixed ds v = some out)
    (a : Nat → Bool) :
    (∀ d ∈ out, ¬ d.Holds a) ↔ ∃ b : Bool,∀ d ∈ ds, ¬ d.Holds (Function.update a v b) := by
  obtain ⟨_,shape | shape⟩ := offer_shape found
  · obtain ⟨d,part,rfl⟩ := shape
    have here := touched_mem (show d ∈ touches v ds from by simp [part])
    constructor
    · intro rest
      obtain ⟨b,avoids⟩ := decline_single names (fit d here.1) here.2 a
      apply Exists.intro b
      apply (avoids_partition ds v (Function.update a v b)).mpr
      exact ⟨by simpa only [part,List.forall_mem_singleton] using avoids,
        (parked_update ds v a b).mpr rest⟩
    · rintro ⟨b,model⟩
      exact (parked_update ds v a b).mp ((avoids_partition ..).mp model).2
  · obtain ⟨d,e,p,q,part,dp,ep,rfl⟩ := shape
    have hd := (touched_mem (show d ∈ touches v ds from by simp [part])).1
    have he := (touched_mem (show e ∈ touches v ds from by simp [part])).1
    constructor
    · intro accept
      have pair := accept _ List.mem_cons_self
      have rest : ∀ g ∈ parked v ds, ¬ g.Holds a :=
        fun g seen => accept g (List.mem_cons_of_mem _ seen)
      obtain ⟨b,branches⟩ := (merge_exact names (fit d hd) (fit e he) dp ep a).mp pair
      apply Exists.intro b
      apply (avoids_partition ds v (Function.update a v b)).mpr
      refine ⟨?_,(parked_update ds v a b).mpr rest⟩
      rw [part]
      exact List.forall_mem_cons.mpr ⟨branches.1,List.forall_mem_singleton.mpr branches.2⟩
    · rintro ⟨b,model⟩
      obtain ⟨branches,rest⟩ := (avoids_partition ds v (Function.update a v b)).mp model
      have pair : ¬ d.Holds (Function.update a v b) ∧ ¬ e.Holds (Function.update a v b) := by
        rw [part] at branches
        have both := List.forall_mem_cons.mp branches
        exact ⟨both.1,both.2 e List.mem_cons_self⟩
      exact List.forall_mem_cons.mpr
        ⟨(merge_exact names (fit d hd) (fit e he) dp ep a).mpr ⟨b,pair⟩,
          (parked_update ds v a b).mp rest⟩

theorem offer_exact {ns fixed : List Nat} {ds out : Denials} {v : Nat} {f : CNF Nat}
    (protect : ∀ x ∈ f.vars,x ∈ fixed) (names : ns.Nodup) (fit : Fits ns ds)
    (found : offer ns fixed ds v = some out) :
    (∃ a,Models (f,out) a) ↔ ∃ a,Models (f,ds) a := by
  have outside := (offer_shape found).1
  have preserve (a : Nat → Bool) (b : Bool) :
      f.eval (Function.update a v b) = f.eval a := by
    apply CNF.eval_congr
    intro x used
    have unequal : x ≠ v := by intro eq; subst x; exact outside (protect v used)
    exact Function.update_of_ne unequal b a
  constructor
  · rintro ⟨a,on,accept⟩
    obtain ⟨b,all⟩ := (offer_lifts names fit found a).mp accept
    exact ⟨Function.update a v b,(preserve a b).trans on,all⟩
  · rintro ⟨a,on,accept⟩
    have same : Function.update a v (a v) = a := Function.update_eq_self v a
    exact ⟨a,on,(offer_lifts names fit found a).mpr ⟨a v,by simpa only [same] using accept⟩⟩

theorem offer_fits {ns fixed : List Nat} {ds out : Denials} {v : Nat}
    (fit : Fits ns ds) (found : offer ns fixed ds v = some out) : Fits ns out := by
  obtain ⟨_,shape | shape⟩ := offer_shape found
  · obtain ⟨_,_,rfl⟩ := shape
    exact fun _ used => fit _ (parked_mem used).1
  · obtain ⟨d,e,p,q,part,dp,ep,rfl⟩ := shape
    have hd := (touched_mem (show d ∈ touches v ds from by simp [part])).1
    have he := (touched_mem (show e ∈ touches v ds from by simp [part])).1
    exact List.forall_mem_cons.mpr ⟨merge_board (fit d hd) (fit e he),
      fun _ used => fit _ (parked_mem used).1⟩

private theorem filter_partition_sum {α : Type} (test : α → Bool) (cost : α → Nat) (xs : List α) :
    ((xs.filter test).map cost).sum + ((xs.filter fun x => !test x).map cost).sum = (xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases chosen : test x <;> simp only [List.filter_cons,chosen,Bool.not_false,Bool.not_true,ite_true,
      Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons] at ih ⊢ <;> omega

theorem offer_decreases {ns fixed : List Nat} {ds out : Denials} {v : Nat}
    (found : offer ns fixed ds v = some out) : out.length < ds.length := by
  have lengths : (touches v ds).length + (parked v ds).length = ds.length := by
    simpa [touches,parked,List.map_const',List.sum_replicate] using filter_partition_sum (hit v) (fun _ => 1) ds
  obtain ⟨_,shape | shape⟩ := offer_shape found
  · obtain ⟨d,part,rfl⟩ := shape
    simp only [part,List.length_singleton] at lengths
    omega
  · obtain ⟨d,e,p,q,part,_,_,rfl⟩ := shape
    simp only [part,List.length_cons,List.length_nil] at lengths ⊢
    omega

def mass (ds : Denials) : Nat := (ds.map List.length).sum

theorem offer_mass {ns fixed : List Nat} {ds out : Denials} {v : Nat}
    (found : offer ns fixed ds v = some out) : mass out < mass ds := by
  have measured : mass (touches v ds) + mass (parked v ds) = mass ds :=
    filter_partition_sum (hit v) List.length ds
  obtain ⟨_,shape | shape⟩ := offer_shape found
  · obtain ⟨d,part,rfl⟩ := shape
    have seen := (touched_mem (show d ∈ touches v ds from by simp [part])).2
    obtain ⟨p,pick⟩ := Option.isSome_iff_exists.mp seen
    have has := (pivot_spec pick).1
    have nonempty : 0 < d.length := List.length_pos_of_mem has
    simp only [part,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at measured ⊢
    omega
  · obtain ⟨d,e,p,q,part,dp,ep,rfl⟩ := shape
    have saves := merge_saves_row (ns := ns) dp ep
    simp only [part,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at measured ⊢
    omega

#print axioms offer_lifts
#print axioms offer_exact
#print axioms offer_fits
#print axioms offer_decreases
#print axioms offer_mass

end CanonicalResidual.AffinePrivateDenialPair
