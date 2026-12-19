import ResidualAffineDenialOrbit
import ResidualAffineCoverMultiplicity
import ResidualAffineCoverPhaseBudget

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board)
open AffineRelativeBasis (holds_append)
open AffineCoverLeaf (Query Denials SAT strip)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
open DenialRank (value_zero)
local notation "signedValue" => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.value
local notation "supportWitness" => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.witness

set_option maxRecDepth 17000
set_option maxHeartbeats 4300000

abbrev Plan := List Nat × Equations
abbrev State := Bool × Denials
abbrev Fits := fun (ns : List Nat) (ds : Denials) => ∀ d ∈ ds,Board ns d

def scope (q : Query) : List Nat := XORSAT.labels (q.1 ++ q.2.flatten)
def plan (q : Query) : Plan := (scope q,q.1)

def start (q : Query) : State := (false,q.2.map (AffineRows.normalize (scope q)))

def kernel (p : Plan) (rest : Denials) : Equations := p.2 ++ rest.flatten

def pivot (fixed d : Equations) : Option Eqn := d.find? (direction fixed)

private theorem pivot_ok {fixed d : Equations} {e : Eqn} (hit : pivot fixed d = some e) :
    e ∈ d ∧ direction fixed e = true :=
  ⟨List.mem_of_find?_eq_some hit,List.find?_some hit⟩

def recover (ns : List Nat) (f : Equations) : Option Pins :=
  Nonnegative.witness (([(f,1)],[]),ns)

private theorem witness_nonnegative (f : Equations) : Nonnegative.NonnegativeValues [(f,1)] := by
  intro a
  classical
  by_cases h : f.Holds a <;> simp [SignedCoverStream.value,indicator,h]

theorem recover_available (ns : List Nat) (f : Equations) :
    (recover ns f).isSome = true ↔ XORSAT.Satisfiable f := by
  classical
  unfold recover
  rw [Nonnegative.witness_eq _ (witness_nonnegative f)]
  have meaning : (∃ a : Assignment, AffineSystem.Holds ([] : Equations) a ∧ signedValue a [(f,1)] ≠ 0) ↔
      XORSAT.Satisfiable f := by
    apply exists_congr
    intro a
    by_cases h : f.Holds a <;> simp [SignedCoverStream.value,indicator,h,show AffineSystem.Holds ([] : Equations) a from by simp [AffineSystem.Holds]]
  have empty := (witness_none (([(f,1)],[]),ns)).trans (not_congr meaning)
  cases hit : supportWitness (([(f,1)],[]),ns) with
  | none => simp [empty.mp hit]
  | some w =>
    have existsModel : XORSAT.Satisfiable f := by
      by_contra no
      rw [empty.mpr no] at hit
      contradiction
    simp [existsModel]


theorem recover_sound {ns : List Nat} {f : Equations} {w : Pins}
    (inside : Local ns f) (got : recover ns f = some w) : f.Holds (read w) := by
  have known : supportWitness (([(f,1)],[]),ns) = some w := by
    simpa only [recover,Nonnegative.witness_eq (([(f,1)],[]),ns) (witness_nonnegative f)] using got
  have cover : names [(f,1)] ⊆ ns := by
    intro v hv
    have h : v ∈ XORSAT.labels f := by simpa [names] using hv
    obtain ⟨e,used,has⟩ := XORSAT.mem_labels.mp h
    exact inside e used has
  have nz := (witness_exact (p := (([(f,1)],[]),ns)) known cover (by simp [Local])).2
  by_contra missing
  classical
  exact nz (by simp [SignedCoverStream.value,indicator,missing])

private theorem strip_mem {ds : Denials} {d e : Equations} :
    e ∈ strip ds d ↔ e ∈ ds ∧ e ≠ d := by
  simp [strip,bne]

def trySingle (p : Plan) (ds : Denials) (d : Equations) : Option Denials :=
  let rest := strip ds d
  if (pivot (kernel p rest) d).isSome then some rest else none

def tryPair (p : Plan) (ds : Denials) (d e : Equations) : Option Denials :=
  if d == e then none else
    let rest := strip (strip ds d) e
    let fixed := kernel p rest
    (pivot fixed d).bind fun x =>
      (pivot fixed e).bind fun y =>
        (recover p.1 (rowWith true x :: rowWith true y :: zeroRows fixed)).map fun w =>
          merge p.1 (read w) d e x y :: rest

private theorem single_shape {p : Plan} {ds out : Denials} {d : Equations}
    (got : trySingle p ds d = some out) :
    out = strip ds d ∧ ∃ x ∈ d,direction (kernel p out) x = true := by
  unfold trySingle at got
  dsimp only at got
  split at got
  · rename_i somePivot
    obtain rfl := (Option.some.inj got).symm
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp somePivot
    exact ⟨rfl,x,pivot_ok hx⟩
  · contradiction

private theorem pair_shape {p : Plan} {ds out : Denials} {d e : Equations}
    (got : tryPair p ds d e = some out) :
    d ≠ e ∧ ∃ x y w, x ∈ d ∧ y ∈ e ∧
      recover p.1 (rowWith true x :: rowWith true y :: zeroRows (kernel p (strip (strip ds d) e))) = some w ∧
      out = merge p.1 (read w) d e x y :: strip (strip ds d) e := by
  unfold tryPair at got
  split at got
  · contradiction
  · rename_i different
    let rest := strip (strip ds d) e
    let fixed := kernel p rest
    change ((pivot fixed d).bind fun x => (pivot fixed e).bind fun y =>
      (recover p.1 (rowWith true x :: rowWith true y :: zeroRows fixed)).map fun w =>
        merge p.1 (read w) d e x y :: rest) = some out at got
    obtain ⟨x,hx,later⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨y,hy,last⟩ := Option.bind_eq_some_iff.mp later
    obtain ⟨w,hw,hout⟩ := Option.map_eq_some_iff.mp last
    exact ⟨fun eq => different (beq_iff_eq.mpr eq),x,y,w,(pivot_ok hx).1,(pivot_ok hy).1,hw,hout.symm⟩

theorem tryPair_available (p : Plan) (ds : Denials) {d e : Equations} (distinct : d ≠ e) :
    (tryPair p ds d e).isSome = true ↔
      (∃ x ∈ d, direction (kernel p (strip (strip ds d) e)) x = true) ∧
      (∃ y ∈ e, direction (kernel p (strip (strip ds d) e)) y = true) := by
  let fixed := kernel p (strip (strip ds d) e)
  constructor
  · intro found
    obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨_,x,y,w,hx,hy,known,_⟩ := pair_shape hit
    have fit := (recover_available ..).mp (by rw [known]; rfl)
    have both := (joint_direction fixed x y).mp fit
    exact ⟨⟨x,hx,both.1⟩,⟨y,hy,both.2⟩⟩
  · rintro ⟨left,right⟩
    have get (r : Equations) (on : ∃ x ∈ r,direction fixed x = true) :
        ∃ x, pivot fixed r = some x := by
      cases found : pivot fixed r with
      | none =>
        obtain ⟨x,used,on⟩ := on
        exact ((List.find?_eq_none.mp found x used) on).elim
      | some x => exact ⟨x,rfl⟩
    obtain ⟨x,dx⟩ := get d left
    obtain ⟨y,dy⟩ := get e right
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ((recover_available p.1 _).mpr
      ((joint_direction fixed x y).mpr ⟨(pivot_ok dx).2,(pivot_ok dy).2⟩))
    simp only [tryPair,show (d==e) = false from Bool.eq_false_iff.mpr (fun h => distinct (beq_iff_eq.mp h)),
      Bool.false_eq_true,ite_false,show pivot (kernel p (strip (strip ds d) e)) d = some x from dx,
      show pivot (kernel p (strip (strip ds d) e)) e = some y from dy,Option.bind_some,
      show recover p.1 (rowWith true x :: rowWith true y :: zeroRows (kernel p (strip (strip ds d) e))) = some w from hw,
      Option.map_some,Option.isSome_some]

private theorem quiet_parts {p : Plan} {ds : Denials} {h : Assignment}
    (quiet : (zeroRows (kernel p ds)).Holds h) :
    (zeroRows p.2).Holds h ∧ ∀ r ∈ ds,(zeroRows r).Holds h := by
  have info := (zeroRows_exact ..).mp quiet
  exact ⟨(zeroRows_exact ..).mpr fun e he => info e (List.mem_append_left _ he),
    fun r hr => (zeroRows_exact ..).mpr fun e he =>
      info e (List.mem_append_right _ (List.mem_flatten.mpr ⟨r,hr,he⟩))⟩

private theorem repair_single {d : Equations} {h a : Assignment} {e : Eqn}
    (row : e ∈ d) (on : reading h e = true) :
    ∃ b : Bool, ¬ d.Holds (if b then moved a h else a) := by
  by_cases ha : d.Holds a
  · refine ⟨true,fun miss => ?_⟩
    have flip := (value_zero ..).mpr (miss e row)
    change DenialRank.value e (moved a h) = false at flip
    rw [reading_move,(value_zero ..).mpr (ha e row),on] at flip
    exact Bool.noConfusion flip
  · exact ⟨false,ha⟩

private theorem preserve_remaining {p : Plan} {ds : Denials} {h : Assignment}
    (quiet : (zeroRows (kernel p ds)).Holds h) (a : Assignment) (b : Bool) :
    AffineCoverClosure.Holds (p.2,ds) (if b then moved a h else a) ↔
      AffineCoverClosure.Holds (p.2,ds) a := by
  obtain ⟨base,denials⟩ := quiet_parts quiet
  cases b
  · rfl
  · exact (zeroRows_preserve base a).and
      (forall₂_congr fun r hr => not_congr (zeroRows_preserve (denials r hr) a))

theorem trySingle_exact {p : Plan} {ds out : Denials} {d : Equations}
    (_used : d ∈ ds) (hit : trySingle p ds d = some out) :
    SAT (p.2,out) ↔ SAT (p.2,ds) := by
  obtain ⟨rfl,e,he,response⟩ := single_shape hit
  obtain ⟨h,quiet,on⟩ := (direction_exact ..).mp response
  constructor
  · rintro ⟨a,base,keeps⟩
    obtain ⟨b,avoids⟩ := repair_single (a := a) he on
    have keep := (preserve_remaining quiet a b).mpr ⟨base,keeps⟩
    refine ⟨_,keep.1,fun r hr => ?_⟩
    by_cases equal : r = d
    · exact equal.symm ▸ avoids
    · exact keep.2 r (strip_mem.mpr ⟨hr,equal⟩)
  · rintro ⟨a,base,all⟩
    exact ⟨a,base,fun r hr => all r (strip_mem.mp hr).1⟩

private theorem kernel_scope {p : Plan} {ds : Denials} (base : Local p.1 p.2) (fit : Fits p.1 ds) :
    Local p.1 (kernel p ds) := by
  intro r used
  rcases List.mem_append.mp used with left | right
  · exact base r left
  · obtain ⟨d,hd,hr⟩ := List.mem_flatten.mp right
    exact (fit d hd r hr).subset

theorem tryPair_exact {p : Plan} {ds out : Denials} {d e : Equations}
    (names : p.1.Nodup) (localBase : Local p.1 p.2) (fit : Fits p.1 ds) (hd : d ∈ ds) (he : e ∈ ds)
    (hit : tryPair p ds d e = some out) :
    SAT (p.2,out) ↔ SAT (p.2,ds) := by
  obtain ⟨_,x,y,w,hx,hy,got,rfl⟩ := pair_shape hit
  let rest := strip (strip ds d) e
  have subset : rest ⊆ ds := fun r hr => (strip_mem.mp (strip_mem.mp hr).1).1
  have source := kernel_scope localBase (fun d hd => fit d (subset hd))
  have localRows : Local p.1 (rowWith true x :: rowWith true y :: zeroRows (kernel p rest)) := by
    intro r hr
    simp only [List.mem_cons,zeroRows] at hr
    rcases hr with rfl | rfl | later
    · exact (fit d hd x hx).subset
    · exact (fit e he y hy).subset
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp later
      exact source u hu
  obtain ⟨hx',hy',quiet⟩ := (PairHalf.holds_cons ..).mp
    (recover_sound localRows got) |>.imp_right ((PairHalf.holds_cons ..).mp)
  constructor
  · rintro ⟨a,base,all⟩
    obtain ⟨b,noD,noE⟩ := (merge_exact names (fit d hd) (fit e he) hx hy hx' hy' a).mp
      (all _ List.mem_cons_self)
    have kept := (preserve_remaining (ds := rest) quiet a b).mpr
      ⟨base,fun r hr => all r (List.mem_cons_of_mem _ hr)⟩
    refine ⟨_,kept.1,fun r hr => ?_⟩
    by_cases eqD : r = d
    · exact eqD.symm ▸ noD
    · by_cases eqE : r = e
      · exact eqE.symm ▸ noE
      · exact kept.2 r (strip_mem.mpr ⟨strip_mem.mpr ⟨hr,eqD⟩,eqE⟩)
  · rintro ⟨a,base,all⟩
    have avoids := (merge_exact names (fit d hd) (fit e he) hx hy hx' hy' a).mpr ⟨false,all d hd,all e he⟩
    exact ⟨a,base,List.forall_mem_cons.mpr ⟨avoids,fun r hr => all r (subset hr)⟩⟩

private theorem pair_mem {ds : Denials} {de : Equations × Equations}
    (used : de ∈ AffineCoverMultiplicity.pairs ds) : de.1 ∈ ds ∧ de.2 ∈ ds := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    rw [AffineCoverMultiplicity.pairs_cons,List.mem_append] at used
    rcases used with first | later
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp first
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ he⟩
    · exact ⟨List.mem_cons_of_mem _ (ih later).1,List.mem_cons_of_mem _ (ih later).2⟩

def pick (p : Plan) (ds : Denials) : Option Denials :=
  (ds.findSome? (trySingle p ds)).orElse fun _ =>
    (AffineCoverMultiplicity.pairs ds).findSome? fun (d,e) => tryPair p ds d e

theorem pick_exact {p : Plan} {ds out : Denials} (names : p.1.Nodup)
    (inside : Local p.1 p.2) (fit : Fits p.1 ds) (found : pick p ds = some out) :
    SAT (p.2,out) ↔ SAT (p.2,ds) := by
  cases single : ds.findSome? (trySingle p ds) with
  | none =>
    have hit : (AffineCoverMultiplicity.pairs ds).findSome? (fun (d,e) => tryPair p ds d e) = some out := by
      simpa only [pick,single,Option.orElse_none] using found
    obtain ⟨de,hd,hr⟩ := List.exists_of_findSome?_eq_some hit
    exact tryPair_exact names inside fit (pair_mem hd).1 (pair_mem hd).2 hr
  | some selected =>
    obtain rfl := Option.some.inj (by simpa only [pick,single,Option.orElse_some] using found)
    obtain ⟨d,hd,hit⟩ := List.exists_of_findSome?_eq_some single
    exact trySingle_exact hd hit

theorem pick_fits {p : Plan} {ds out : Denials} (fit : Fits p.1 ds) (found : pick p ds = some out) :
    Fits p.1 out := by
  cases single : ds.findSome? (trySingle p ds) with
  | none =>
    have hit : (AffineCoverMultiplicity.pairs ds).findSome? (fun (d,e) => tryPair p ds d e) = some out := by
      simpa only [pick,single,Option.orElse_none] using found
    obtain ⟨⟨d,e⟩,used,hr⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨_,x,y,w,_,_,_,rfl⟩ := pair_shape hr
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | keeps
    · exact merge_board (fit d (pair_mem used).1) (fit e (pair_mem used).2)
    · exact fit d' (strip_mem.mp (strip_mem.mp keeps).1).1
  | some chosen =>
    obtain rfl := Option.some.inj (by simpa only [pick,single,Option.orElse_some] using found)
    obtain ⟨d,_,hit⟩ := List.exists_of_findSome?_eq_some single
    obtain ⟨rfl,_⟩ := single_shape hit
    exact fun g hg => fit g (strip_mem.mp hg).1

private theorem strip_mass {ds : Denials} {d : Equations} (used : d ∈ ds) :
    (strip ds d).flatten.length + d.length ≤ ds.flatten.length := by
  induction ds with
  | nil => contradiction
  | cons t ts ih =>
    rcases List.mem_cons.mp used with rfl | listed
    · have bound := (AffineCoverLeaf.strip_sublist ts d).flatten.length_le
      simp only [strip,List.filter_cons,bne_self_eq_false,List.flatten_cons,List.length_append]
      change (strip ts d).flatten.length + d.length ≤ d.length+ts.flatten.length
      omega
    · have amount := ih listed
      by_cases eq : t = d
      · subst t
        simp only [strip,List.filter_cons,bne_self_eq_false,List.flatten_cons,List.length_append]
        change (strip ts d).flatten.length + d.length ≤ d.length+ts.flatten.length
        omega
      · simp only [strip,List.filter_cons,bne_iff_ne,ite_eq_left eq,List.flatten_cons,List.length_append]
        change t.length+(strip ts d).flatten.length+d.length ≤ t.length+ts.flatten.length
        omega

theorem pick_bounds {p : Plan} {ds out : Denials} (inside : Local p.1 p.2) (fit : Fits p.1 ds) (found : pick p ds = some out) :
    out.length < ds.length ∧ out.flatten.length ≤ ds.flatten.length := by
  cases single : ds.findSome? (trySingle p ds) with
  | none =>
    have hit : (AffineCoverMultiplicity.pairs ds).findSome? (fun (d,e) => tryPair p ds d e) = some out := by
      simpa only [pick,single,Option.orElse_none] using found
    obtain ⟨⟨d,e⟩,used,hr⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨different,x,y,w,hx,hy,got,rfl⟩ := pair_shape hr
    have hd : d ∈ ds := (pair_mem used).1
    have he : e ∈ strip ds d := strip_mem.mpr ⟨(pair_mem used).2,Ne.symm different⟩
    have dCount := AffineCoverLeaf.strip_short (ds := ds) hd
    have eCount := AffineCoverLeaf.strip_short he
    have dMass := strip_mass hd
    have eMass := strip_mass he
    have sub (r : Equations) (hr : r ∈ strip (strip ds d) e) : r ∈ ds :=
      (strip_mem.mp (strip_mem.mp hr).1).1
    have source := kernel_scope inside (fun r hr => fit r (sub r hr))
    have localRows : Local p.1 (rowWith true x :: rowWith true y :: zeroRows (kernel p (strip (strip ds d) e))) := by
      intro r hr
      simp only [List.mem_cons,zeroRows] at hr
      rcases hr with rfl | rfl | later
      · exact (fit d hd x hx).subset
      · exact (fit e (strip_mem.mp he).1 y hy).subset
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp later
        exact source u hu
    obtain ⟨first,second,_⟩ := (PairHalf.holds_cons ..).mp
      (recover_sound localRows got) |>.imp_right ((PairHalf.holds_cons ..).mp)
    have smaller := merge_short (ns := p.1) (h := read w) hx hy first second
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega
  | some chosen =>
    obtain rfl := Option.some.inj (by simpa only [pick,single,Option.orElse_some] using found)
    obtain ⟨d,hd,hit⟩ := List.exists_of_findSome?_eq_some single
    obtain ⟨rfl,_⟩ := single_shape hit
    exact ⟨AffineCoverLeaf.strip_short hd,(AffineCoverLeaf.strip_sublist _ _).flatten.length_le⟩


def tick (p : Plan) (s : State) : State :=
  if s.1 then s else
    match pick p s.2 with
    | none => (true,s.2)
    | some ds => (false,ds)

def trace (q : Query) : State := (tick (plan q))^[q.2.length+1] (start q)

def reduced (q : Query) : Query := (q.1,(trace q).2)

theorem start_fits (q : Query) : Fits (plan q).1 (start q).2 := by
  intro d hd
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hd
  exact AffineRows.normalize_board _ _

theorem plan_local (q : Query) : Local (plan q).1 (plan q).2 := by
  intro e he v hv
  exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_left _ he,hv⟩

theorem plan_nodup (q : Query) : (plan q).1.Nodup := XORSAT.nodup_labels _

theorem start_count (q : Query) : (start q).2.length = q.2.length := List.length_map _

theorem start_exact (q : Query) : SAT (q.1,(start q).2) ↔ SAT q := by
  apply exists_congr
  intro a
  refine Iff.rfl.and ?_
  change (∀ d ∈ q.2.map (AffineRows.normalize (scope q)),¬ d.Holds a) ↔ (∀ d ∈ q.2,¬ d.Holds a)
  simp only [List.forall_mem_map]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  apply not_congr
  unfold AffineRows.normalize
  rw [AffineRows.trim_eval]
  simp only [AffineSystem.Holds,List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun he =>
    AffineRows.canonical_eval e (plan_nodup q) (fun v hv =>
      XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ (List.mem_flatten.mpr ⟨d,hd,he⟩),hv⟩) a

theorem tick_fits {p : Plan} {s : State} (fit : Fits p.1 s.2) : Fits p.1 (tick p s).2 := by
  unfold tick
  split
  · exact fit
  · split
    · exact fit
    · rename_i next found
      exact pick_fits fit found

theorem tick_bounds {p : Plan} {s : State} (inside : Local p.1 p.2) (fit : Fits p.1 s.2) :
    (tick p s).2.length ≤ s.2.length ∧ (tick p s).2.flatten.length ≤ s.2.flatten.length := by
  unfold tick
  split
  · exact ⟨le_rfl,le_rfl⟩
  · split
    · exact ⟨le_rfl,le_rfl⟩
    · rename_i next found
      obtain ⟨count,rows⟩ := pick_bounds inside fit found
      exact ⟨count.le,rows⟩

theorem tick_exact {p : Plan} {s : State} (unique : p.1.Nodup)
    (inside : Local p.1 p.2) (fit : Fits p.1 s.2) : SAT (p.2,(tick p s).2) ↔ SAT (p.2,s.2) := by
  unfold tick
  split
  · rfl
  · split
    · rfl
    · rename_i next found
      exact pick_exact unique inside fit found

private theorem iterate_exact (q : Query) (n : Nat) :
    Fits (plan q).1 (((tick (plan q))^[n]) (start q)).2 ∧
    (SAT (q.1,(((tick (plan q))^[n]) (start q)).2) ↔ SAT q) := by
  induction n with
  | zero => exact ⟨start_fits q,start_exact q⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨tick_fits ih.1,(tick_exact (plan_nodup q) (plan_local q) ih.1).trans ih.2⟩

theorem reduced_exact (q : Query) : SAT (reduced q) ↔ SAT q := (iterate_exact q _).2

private theorem tick_incomplete {p : Plan} {s : State} (live : (tick p s).1 = false)
    (inside : Local p.1 p.2) (fit : Fits p.1 s.2) : s.1 = false ∧ (tick p s).2.length < s.2.length := by
  cases flag : s.1 with
  | true => simp [tick,flag] at live
  | false =>
    cases chosen : pick p s.2 with
    | none => simp [tick,flag,chosen] at live
    | some next =>
      exact ⟨rfl,by simpa [tick,flag,chosen] using (pick_bounds inside fit chosen).1⟩


private theorem iterate_incomplete (q : Query) (n : Nat)
    (live : (((tick (plan q))^[n]) (start q)).1 = false) :
    (((tick (plan q))^[n]) (start q)).2.length + n ≤ q.2.length := by
  induction n with
  | zero => rw [Function.iterate_zero_apply,Nat.add_zero,start_count]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at live ⊢
    obtain ⟨prior,small⟩ := tick_incomplete live (plan_local q) (iterate_exact q n).1
    have bound := ih prior
    omega

theorem trace_stops (q : Query) : (trace q).1 = true := by
  by_contra stopped
  have bound := iterate_incomplete q (q.2.length+1) (Bool.eq_false_iff.mpr stopped)
  omega

theorem trace_fixed (q : Query) : pick (plan q) (trace q).2 = none := by
  have stable (n : Nat) :
      (((tick (plan q))^[n]) (start q)).1 = true →
        pick (plan q) (((tick (plan q))^[n]) (start q)).2 = none := by
    induction n with
    | zero => intro h; contradiction
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold tick
      split
      · exact fun _ => ih ‹_›
      · split
        · rename_i hit
          exact fun _ => hit
        · intro h
          contradiction
  exact stable _ (trace_stops q)


theorem trace_single_obstruction (q : Query) {d : Equations} (used : d ∈ (trace q).2)
    {h : Assignment} (quiet : (zeroRows (kernel (plan q) (strip (trace q).2 d))).Holds h) :
    ∀ e ∈ d, reading h e = false := by
  have exhausted : ((trace q).2.findSome? (trySingle (plan q) (trace q).2)) = none := by
    cases hit : ((trace q).2.findSome? (trySingle (plan q) (trace q).2)) with
    | none => rfl
    | some ds =>
      have fixed := trace_fixed q
      rw [pick,hit,Option.orElse_some] at fixed
      contradiction
  have test := List.findSome?_eq_none_iff.mp exhausted d used
  have absent : pivot (kernel (plan q) (strip (trace q).2 d)) d = none := by
    unfold trySingle at test
    dsimp only at test
    cases hit : pivot (kernel (plan q) (strip (trace q).2 d)) d with
    | none => rfl
    | some e => simp [hit] at test
  intro e he
  apply Bool.eq_false_iff.mpr
  intro on
  exact (List.find?_eq_none.mp absent e he) ((direction_exact ..).mpr ⟨h,quiet,on⟩)

theorem trace_pair_obstruction (q : Query) {d e : Equations}
    (seen : (d,e) ∈ AffineCoverMultiplicity.pairs (trace q).2) (distinct : d ≠ e)
    {h : Assignment} (quiet : (zeroRows (kernel (plan q) (strip (strip (trace q).2 d) e))).Holds h) :
    (∀ r ∈ d, reading h r = false) ∨ (∀ r ∈ e, reading h r = false) := by
  have exhausted : ((AffineCoverMultiplicity.pairs (trace q).2).findSome? (fun (x,y) =>
      tryPair (plan q) (trace q).2 x y)) = none := by
    cases hit : (trace q).2.findSome? (trySingle (plan q) (trace q).2) with
    | none => simpa only [pick,hit,Option.orElse_none] using trace_fixed q
    | some ds =>
      have fixed := trace_fixed q
      rw [pick,hit,Option.orElse_some] at fixed
      contradiction
  have test := List.findSome?_eq_none_iff.mp exhausted (d,e) seen
  classical
  by_contra both
  push Not at both
  obtain ⟨⟨x,hx,xOn⟩,⟨y,hy,yOn⟩⟩ := both
  have can := (tryPair_available (plan q) (trace q).2 distinct).mpr
    ⟨⟨x,hx,(direction_exact ..).mpr ⟨h,quiet,by simpa using xOn⟩⟩,
      ⟨y,hy,(direction_exact ..).mpr ⟨h,quiet,by simpa using yOn⟩⟩⟩
  change tryPair (plan q) (trace q).2 d e = none at test
  rw [test] at can
  contradiction

#print axioms recover_available
#print axioms recover_sound
#print axioms tryPair_available
#print axioms pick_exact
#print axioms pick_bounds
#print axioms reduced_exact
#print axioms trace_fixed
#print axioms trace_single_obstruction
#print axioms trace_pair_obstruction

end CanonicalResidual.PhaseJoin.AffineDenialOrbit
