import ResidualNAEQuadraticParityCoreEventDomains

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace.EventClosure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations pins_hold)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Config := Pins×Domains

def Models (s : Config) (a : Nat → Bool) : Prop :=
  (equations s.1).Holds a ∧ HoldsDomains a s.2

def refine (base : Pins) (ds : Domains) (d : Domain) : Domain :=
  d.filter (fun p=>ds.all (fun t=>supports base t p))

def sweep (base : Pins) (ds : Domains) : Domains := ds.map (refine base ds)

theorem sweep_exact (base : Pins) (ds : Domains) (a : Nat → Bool)
    (fit : (equations base).Holds a) : HoldsDomains a (sweep base ds) ↔ HoldsDomains a ds := by
  constructor
  · intro all d dm
    obtain ⟨p,pm,yes⟩ := all _ (List.mem_map_of_mem dm)
    exact ⟨p,(List.mem_filter.mp pm).1,yes⟩
  · intro all d dm
    obtain ⟨old,om,rfl⟩ := List.mem_map.mp dm
    obtain ⟨p,pm,pfit⟩ := all old om
    refine ⟨p,List.mem_filter.mpr ⟨pm,List.all_eq_true.mpr ?_⟩,pfit⟩
    intro t tm
    obtain ⟨q,qm,qfit⟩ := all t tm
    exact List.any_eq_true.mpr ⟨q,qm,compatible_of_fit a base p q fit pfit qfit⟩

/-- Every surviving alternative in one event may imply a relation, even
    when no alternative lists that relation explicitly. -/
def denies (base q : Pins) (p : Pin) : Bool :=
  !(XORSAT.solve (equations (base++q++[invert p])))

def common (base : Pins) (d : Domain) (p : Pin) : Bool :=
  d.all (fun q=>denies base q p)

def fresh (poolBase : Pins) (ds : Domains) (p : Pin) : Bool :=
  !poolBase.contains p && ds.any (fun d=>common poolBase d p)

def newPins (pool base : Pins) (ds : Domains) : Pins :=
  if ds.any List.isEmpty then [] else (pool.filter (fresh base ds)).dedup

theorem denies_sound (a : Nat → Bool) (base q : Pins) (p : Pin)
    (bfit : (equations base).Holds a) (qfit : (equations q).Holds a)
    (cert : denies base q p=true) : edgeBit a p.1=p.2 := by
  by_contra wrong
  have bad : badPin a p=true := bne_iff_ne.mpr wrong
  have invFit : (equations [invert p]).Holds a := by
    apply (pins_hold _ _).mpr
    intro x xm
    obtain rfl := List.mem_singleton.mp xm
    exact (invert_holds_iff a p).mpr bad
  have yes := compatible_of_fit a base q [invert p] bfit qfit invFit
  simp [denies,compatible] at cert yes
  rw [cert] at yes
  contradiction

theorem new_member (pool base : Pins) (ds : Domains) (p : Pin) (h : p∈newPins pool base ds) :
    p∈(pool.filter (fresh base ds)).dedup := by
  unfold newPins at h
  split at h
  · contradiction
  · exact h

theorem new_pin_sound (a : Nat → Bool) (pool base : Pins) (ds : Domains) (p : Pin)
    (fit : (equations base).Holds a) (all : HoldsDomains a ds) (pm : p ∈ newPins pool base ds) :
    edgeBit a p.1=p.2 := by
  have freshP := (List.mem_filter.mp (List.mem_dedup.mp (new_member pool base ds p pm))).2
  obtain ⟨d,dm,cd⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp freshP).2
  obtain ⟨q,qm,qfit⟩ := all d dm
  exact denies_sound a base q p fit qfit (List.all_eq_true.mp cd q qm)

def step (pool : Pins) (s : Config) : Config :=
  let ds := sweep s.1 s.2
  (s.1++newPins pool s.1 ds,ds)

theorem step_exact (pool : Pins) (s : Config) (a : Nat → Bool) :
    Models (step pool s) a ↔ Models s a := by
  constructor
  · rintro ⟨bfit,all⟩
    have old : (equations s.1).Holds a := (pins_hold _ _).mpr (fun p pm=>
      (pins_hold _ _).mp bfit p (List.mem_append_left _ pm))
    exact ⟨old,(sweep_exact s.1 s.2 a old).mp all⟩
  · rintro ⟨bfit,all⟩
    have all' := (sweep_exact s.1 s.2 a bfit).mpr all
    refine ⟨(pins_hold _ _).mpr ?_,all'⟩
    intro p pm
    rcases List.mem_append.mp pm with old | added
    · exact (pins_hold _ _).mp bfit p old
    · exact new_pin_sound a pool s.1 (sweep s.1 s.2) p bfit all' added

def choiceCount (ds : Domains) : Nat := (ds.map List.length).sum

theorem refine_length (base : Pins) (ds : Domains) (d : Domain) :
    (refine base ds d).length ≤ d.length := List.length_filter_le ..

private theorem map_refine_count (base : Pins) (context ds : Domains) :
    choiceCount (ds.map (refine base context)) ≤ choiceCount ds := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    change (refine base context d).length+choiceCount (ds.map (refine base context)) ≤ d.length+choiceCount ds
    exact Nat.add_le_add (refine_length base context d) ih

private theorem map_refine_eq (base : Pins) (context ds : Domains)
    (h : choiceCount (ds.map (refine base context))=choiceCount ds) :
    ds.map (refine base context)=ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hl := refine_length base context d
    have tl := map_refine_count base context ds
    change (refine base context d).length+choiceCount (ds.map (refine base context))=d.length+choiceCount ds at h
    have he : (refine base context d).length=d.length := by omega
    have listed : (refine base context d).Sublist d := List.filter_sublist
    have head : refine base context d=d := listed.eq_of_length he
    have tail : ds.map (refine base context)=ds := ih (by omega)
    simp [head,tail]

theorem sweep_count (base : Pins) (ds : Domains) : choiceCount (sweep base ds) ≤ choiceCount ds :=
  map_refine_count base ds ds

theorem sweep_strict (base : Pins) (ds : Domains) (h : sweep base ds ≠ ds) :
    choiceCount (sweep base ds) < choiceCount ds := by
  have le := sweep_count base ds
  by_contra no
  have eq : choiceCount (sweep base ds)=choiceCount ds := by omega
  exact h (map_refine_eq base ds ds eq)

theorem new_subset (pool base : Pins) (ds : Domains) : newPins pool base ds ⊆ pool :=
  fun p pm=>(List.mem_filter.mp (List.mem_dedup.mp (new_member pool base ds p pm))).1

theorem new_fresh (pool base : Pins) (ds : Domains) (p : Pin) (h : p ∈ newPins pool base ds) :
    p∉base := by
  have tests := Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.mem_dedup.mp (new_member pool base ds p h))).2
  simpa using tests.1

theorem new_nodup (pool base : Pins) (ds : Domains) : (newPins pool base ds).Nodup := by
  unfold newPins
  split
  · exact List.nodup_nil
  · exact List.nodup_dedup _

theorem step_nodup (pool : Pins) (s : Config) (h : s.1.Nodup) : (step pool s).1.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨h,new_nodup _ _ _,?_⟩
  intro a am b bm eq
  subst b
  exact new_fresh pool s.1 (sweep s.1 s.2) a bm am

theorem step_subset (pool stock : Pins) (s : Config) (base : s.1 ⊆ stock) (cover : pool ⊆ stock) :
    (step pool s).1 ⊆ stock := by
  intro p pm
  exact (List.mem_append.mp pm).elim (fun old=>base old) (fun added=>cover (new_subset _ _ _ added))

theorem step_base_forward (pool : Pins) (s : Config) : s.1 ⊆ (step pool s).1 :=
  fun _ h=>List.mem_append_left _ h

def measure (stock : Pins) (s : Config) : Nat :=
  choiceCount s.2+(stock.length-s.1.length)

theorem step_strict (pool stock : Pins) (s : Config) (nd : s.1.Nodup)
    (sub : s.1 ⊆ stock) (cover : pool ⊆ stock) (changed : step pool s ≠ s) :
    measure stock (step pool s) < measure stock s := by
  have oldBound := nd.length_le_of_subset sub
  have newBound := (step_nodup pool s nd).length_le_of_subset (step_subset pool stock s sub cover)
  have le := sweep_count s.1 s.2
  have baseLen : (step pool s).1.length=s.1.length+(newPins pool s.1 (sweep s.1 s.2)).length :=
    List.length_append
  change choiceCount (sweep s.1 s.2)+(stock.length-(step pool s).1.length)<
    choiceCount s.2+(stock.length-s.1.length)
  by_cases same : sweep s.1 s.2=s.2
  · have added : newPins pool s.1 (sweep s.1 s.2) ≠ [] := by
      intro no
      exact changed (by
        change (s.1++newPins pool s.1 (sweep s.1 s.2),sweep s.1 s.2)=s
        rw [no,List.append_nil,same])
    have pos := List.length_pos_iff.mpr added
    rw [same]
    omega
  · have strict := sweep_strict s.1 s.2 same
    omega

theorem iterate_fixed (pool stock : Pins) (s : Config) (i : Nat)
    (nd : s.1.Nodup) (sub : s.1 ⊆ stock) (cover : pool ⊆ stock)
    (enough : measure stock s ≤ i) :
    step pool ((step pool)^[i] s)=(step pool)^[i] s := by
  induction i generalizing s with
  | zero =>
    by_contra h
    have strict := step_strict pool stock s nd sub cover h
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : step pool s=s
    · rw [h,Function.iterate_fixed h]
      exact h
    · have strict := step_strict pool stock s nd sub cover h
      exact ih (step pool s) (step_nodup pool s nd) (step_subset pool stock s sub cover) (by omega)

def start (s : Config) : Config := (s.1.dedup,s.2)

def closeWith (pool : Pins) (s : Config) : Config :=
  (step pool)^[(choiceCount s.2+pool.length)] (start s)

theorem close_fixed (pool : Pins) (s : Config) : step pool (closeWith pool s)=closeWith pool s := by
  let stock := (start s).1++pool
  have nd : (start s).1.Nodup := List.nodup_dedup _
  have sub : (start s).1 ⊆ stock := fun _ h=>List.mem_append_left _ h
  have cover : pool ⊆ stock := fun _ h=>List.mem_append_right _ h
  have enough : measure stock (start s)=choiceCount s.2+pool.length := by
    unfold measure stock
    rw [List.length_append]
    simp [start]
  exact iterate_fixed pool stock _ _ nd sub cover enough.le

theorem start_exact (s : Config) (a : Nat → Bool) : Models (start s) a ↔ Models s a := by
  simp [Models,start,pins_hold]

theorem close_exact (pool : Pins) (s : Config) (a : Nat → Bool) :
    Models (closeWith pool s) a ↔ Models s a := by
  have inv (i : Nat) : Models ((step pool)^[i] (start s)) a ↔ Models (start s) a := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact (inv _).trans (start_exact s a)

theorem close_supported (pool : Pins) (s : Config) :
    ∀ d ∈ (closeWith pool s).2,∀ p ∈ d,∀ t ∈ (closeWith pool s).2,supports (closeWith pool s).1 t p=true := by
  intro d dm p pm t tm
  have fixed := close_fixed pool s
  have same : sweep (closeWith pool s).1 (closeWith pool s).2=(closeWith pool s).2 := congrArg Prod.snd fixed
  rw [←same] at dm
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp dm
  exact List.all_eq_true.mp (List.mem_filter.mp pm).2 t tm

#print axioms step_exact
#print axioms step_strict
#print axioms close_fixed
#print axioms close_exact
#print axioms close_supported

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace.EventClosure
