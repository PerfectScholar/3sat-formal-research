import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodFrequencyNative
import ResidualAffineReadoutSeparation

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open Frequency (parity)
set_option maxHeartbeats 2300000

abbrev Readouts := List (Nat×Mask)

def equation (f : Mask) : Eqn := ⟨f,false⟩

def display (r : TallyRow) (g : Equations) : Equations :=
  g++(TallyProject.names r.1).map fun x=>equation [x,x]

def Homogeneous (g : Equations) : Prop := g.Holds (fun _=>false)

theorem display_zero (r : TallyRow) (g : Equations) (zero : Homogeneous g) : Homogeneous (display r g) := by
  intro e em
  rcases List.mem_append.mp em with old|new
  · exact zero e old
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp new
    rfl

theorem display_holds (r : TallyRow) (g : Equations) (a : Nat→Bool) : (display r g).Holds a↔g.Holds a := by
  constructor
  · intro fit e em
    exact fit e (List.mem_append_left _ em)
  · intro fit e em
    rcases List.mem_append.mp em with old|new
    · exact fit e old
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp new
      change a x+(a x+false)=false
      cases a x <;> rfl

theorem display_covers (r : TallyRow) (g : Equations) (x : Nat) (xm : x∈TallyProject.names r.1) :
    x∈XORSAT.labels (display r g) :=
  XORSAT.mem_labels.mpr ⟨equation [x,x],List.mem_append_right _ (List.mem_map_of_mem xm),by simp [equation]⟩

def reads (g : Equations) : Readouts :=
  (SignedAffineStamps.analyze g).2.map fun p=>(p.1,Readout.support (XORSAT.labels g) p.2.coeffs)

def support (g : Equations) (x : Nat) : Mask :=
  Readout.support (XORSAT.labels g) (SignedAffineStamps.stamp (SignedAffineStamps.certificate g).1 (XORSAT.labels g) x).2.coeffs

theorem reads_eq (g : Equations) : reads g=(XORSAT.labels g).map fun x=>(x,support g x) := by
  simp [reads,SignedAffineStamps.analyze,SignedAffineStamps.stamps,support,List.map_map,Function.comp_def,SignedAffineStamps.stamp]

theorem support_sublist (g : Equations) (x : Nat) : (support g x).Sublist (XORSAT.labels g) := Readout.support_sublist _ _

theorem stamp_zero (g : Equations) (zero : Homogeneous g) (x : Nat) (xm : x∈XORSAT.labels g) :
    (SignedAffineStamps.stamp (SignedAffineStamps.certificate g).1 (XORSAT.labels g) x).2.rhs=false := by
  have val := SignedAffineStamps.stamp_value g zero xm
  rw [AffineSharedElimination.residual,Readout.dot_support] at val
  have zeroSum (xs : Mask) : (xs.map (fun _=>false)).sum=false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.sum_cons,ih]; rfl
  rw [zeroSum,show (false:Bool)=0 from rfl,zero_add] at val
  exact val

theorem read_exact (g : Equations) (zero : Homogeneous g) (a : Nat→Bool) (fit : g.Holds a)
    (x : Nat) (xm : x∈XORSAT.labels g) : ((support g x).map a).sum=a x := by
  have value := SignedAffineStamps.stamp_value g fit xm
  rw [AffineSharedElimination.residual,Readout.dot_support,stamp_zero g zero x xm] at value
  simpa only [support,show (false:Bool)=0 from rfl,add_zero] using value

def column (rs : Readouts) (x : Nat) : Mask := (rs.filter fun p=>p.2.contains x).map Prod.fst

theorem column_exact (g : Equations) (x v : Nat) (vm : v∈XORSAT.labels g) :
    (column (reads g) x).contains v=(support g v).contains x := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.contains_iff_mem,reads_eq]
  constructor
  · intro hit
    obtain ⟨p,pm,eq⟩ := List.mem_map.mp hit
    obtain ⟨old,yes⟩ := List.mem_filter.mp pm
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp old
    change w=v at eq
    subst w
    exact List.contains_iff_mem.mp yes
  · intro hit
    apply List.mem_map.mpr
    refine ⟨(v,support g v),List.mem_filter.mpr ⟨List.mem_map_of_mem vm,List.contains_iff_mem.mpr hit⟩,rfl⟩

theorem column_scope (g : Equations) (x : Nat) : column (reads g) x⊆XORSAT.labels g := by
  intro v vm
  obtain ⟨p,pm,eq⟩ := List.mem_map.mp vm
  have listed := (List.mem_filter.mp pm).1
  rw [reads_eq] at listed
  obtain ⟨w,wm,rfl⟩ := List.mem_map.mp listed
  exact eq ▸ wm

def generators (g : Equations) : List Mask :=
  let rs := reads g
  (XORSAT.labels g).map (column rs)

private theorem sum_unit (xs : List Nat) (unique : xs.Nodup) (x : Nat) :
    (xs.map (fun v=>v==x)).sum=xs.contains x := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp unique
    rw [List.map_cons,List.sum_cons,ih nd,List.contains_cons]
    by_cases eq : v=x
    · subst v
      simp [away,Bool.zero_eq_false]
    · have no : (x==v)=false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      have no' : (v==x)=false := beq_eq_false_iff_ne.mpr eq
      rw [no,no']
      cases vs.contains x <;> rfl

theorem generator_model (g : Equations) (zero : Homogeneous g) (x : Nat) :
    g.Holds (column (reads g) x).contains := by
  have live : (SignedAffineStamps.certificate g).2=true :=
    (SignedAffineStamps.analyze_live g).mpr ⟨fun _=>false,zero⟩
  let seed := (XORSAT.labels g).map (fun v=>v==x)
  obtain ⟨a,fit,agrees⟩ := SignedAffineStamps.seed_model g live (show seed.length=(XORSAT.labels g).length from List.length_map _)
  intro e em
  have eq : e.vars.map (column (reads g) x).contains=e.vars.map a := by
    apply List.map_congr_left
    intro v vm
    have known := XORSAT.mem_labels.mpr ⟨e,em,vm⟩
    rw [column_exact g x v known,←agrees v known]
    unfold AffineSharedElimination.residual seed
    rw [Readout.dot_support,stamp_zero g zero v known]
    simpa only [support,show (false:Bool)=0 from rfl,add_zero] using
      (sum_unit (support g v) ((support_sublist g v).nodup (XORSAT.nodup_labels g)) x).symm
  unfold AffineEquation.Holds
  rw [eq]
  exact fit e em

def combine : List Mask→Mask
  | []=>[]
  | m::ms=>xorMask m (combine ms)

theorem combine_contains (ms : List Mask) (v : Nat) : (combine ms).contains v=(ms.map fun m=>m.contains v).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change (xorMask m (combine ms)).contains v=m.contains v+(ms.map fun m=>m.contains v).sum
    rw [xorMask_contains,ih,Bool.add_eq_xor]

theorem combine_stable (r : TallyRow) (ms : List Mask) (all : ∀ m∈ms,Stable r m) : Stable r (combine ms) := by
  induction ms with
  | nil =>
    intro a
    have same : flipModel [] a=a := by funext x; simp [flipModel]
    rw [show combine []=[] from rfl,same]
  | cons m ms ih =>
    exact stable_closed r m (combine ms) (all m List.mem_cons_self) (ih (fun x xm=>all x (List.mem_cons_of_mem _ xm)))

private theorem filter_sum (ns ks : Mask) (unique : ns.Nodup) (sub : ks.Sublist ns) (a : Nat→Bool) :
    (ns.map (fun x=>if x∈ks then a x else false)).sum=(ks.map a).sum := by
  rw [←List.sum_toFinset _ unique,←List.sum_toFinset _ (sub.nodup unique)]
  have eq : ns.toFinset.filter (fun x=>x∈ks)=ks.toFinset := by
    ext x
    simp only [Finset.mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun h=>⟨sub.subset h,h⟩⟩
  rw [←eq,Finset.sum_filter]
  rfl

def represent (g : Equations) (m : Mask) : Mask :=
  combine ((XORSAT.labels g).map fun x=>if m.contains x then column (reads g) x else [])

theorem represent_exact (g : Equations) (zero : Homogeneous g) (m : Mask) (fit : g.Holds m.contains)
    (v : Nat) (vm : v∈XORSAT.labels g) : (represent g m).contains v=m.contains v := by
  rw [represent,combine_contains,List.map_map]
  have eq : ((XORSAT.labels g).map fun x=>(if m.contains x then column (reads g) x else []).contains v)=
    (XORSAT.labels g).map (fun x=>if x∈support g v then m.contains x else false) := by
    apply List.map_congr_left
    intro x _
    by_cases h : m.contains x=true
    · rw [ite_eq_left h,column_exact g x v vm]
      have hm := List.contains_iff_mem.mp h
      by_cases s : x∈support g v <;> simp [s,hm]
    · rw [ite_eq_right h]
      have h' : m.contains x=false := Bool.eq_false_iff.mpr h
      simp only [List.contains_nil,h',ite_self]
  change ((XORSAT.labels g).map (fun x=>(if m.contains x then column (reads g) x else []).contains v)).sum=m.contains v
  rw [eq,filter_sum _ _ (XORSAT.nodup_labels g) (support_sublist g v)]
  exact read_exact g zero m.contains fit v vm

theorem stable_transfer (r : TallyRow) (m n : Mask) (same : ∀ x∈TallyProject.names r.1,m.contains x=n.contains x)
    (stable : Stable r m) : Stable r n := by
  intro a
  have eq : Gram.read (flipModel m a) r.1=Gram.read (flipModel n a) r.1 := by
    apply TallyProject.read_agree
    intro p pm
    rw [flipModel,flipModel,same _ (List.mem_map_of_mem pm)]
  exact (stable a).trans (by unfold Direction.Holds; rw [eq])

theorem generators_suffice (r : TallyRow) (g : Equations) (zero : Homogeneous g)
    (all : ∀ m∈generators (display r g),Stable r m) (m : Mask) (fit : g.Holds m.contains) : Stable r m := by
  let F := display r g
  have hz := display_zero r g zero
  have stable : Stable r (represent F m) := by
    apply combine_stable
    intro k km
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp km
    cases h : m.contains x with
    | false =>
      simp
      intro a
      have eq : flipModel [] a=a := by funext v; simp [flipModel]
      rw [eq]
    | true =>
      simp only [ite_true]
      exact all _ (List.mem_map_of_mem xm)
  have fitF := (display_holds r g m.contains).mpr fit
  exact stable_transfer r _ m (fun x xm=>represent_exact F hz m fitF x (display_covers r g x xm)) stable

def badMask (cap : Nat) (r : TallyRow) (g : Equations) : Option Mask :=
  (generators (display r g)).find? fun m=> !splitCheck cap r m

theorem bad_mask_none (cap : Nat) (r : TallyRow) (g : Equations) (valid : TallyProject.Valid cap r)
    (zero : Homogeneous g) (found : badMask cap r g=none) : ∀ m,g.Holds m.contains→Stable r m := by
  apply generators_suffice r g zero
  intro m mm
  have no := List.find?_eq_none.mp found m mm
  exact (split_check_exact cap r m valid).mp (by simpa using no)

theorem bad_mask_some (cap : Nat) (r : TallyRow) (g : Equations) (valid : TallyProject.Valid cap r)
    (zero : Homogeneous g) (m : Mask) (found : badMask cap r g=some m) :
    g.Holds m.contains ∧ ¬Stable r m := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  have fit := generator_model _ (display_zero r g zero) x
  have no := List.find?_some found
  exact ⟨(display_holds r g _).mp fit,fun stable=>by
    have yes := (split_check_exact cap r _ valid).mpr stable
    simp [yes] at no⟩

theorem parity_equation (f m : Mask) : (equation f).Holds m.contains↔parity f m=false := by
  have eq : (f.map m.contains).sum=parity f m := by
    induction f with
    | nil => rfl
    | cons x xs ih => simp [parity,ih,Bool.add_eq_xor]
  change (f.map m.contains).sum=false↔parity f m=false
  rw [eq]

def offer (cap : Nat) (r : TallyRow) (g : Equations) : Option Mask :=
  (badMask cap r g).bind (Frequency.separate cap r)

theorem offer_none (cap : Nat) (r : TallyRow) (g : Equations) (valid : TallyProject.Valid cap r)
    (zero : Homogeneous g) (found : offer cap r g=none) : ∀ m,g.Holds m.contains→Stable r m := by
  cases h : badMask cap r g with
  | none => exact bad_mask_none cap r g valid zero h
  | some m =>
    have no := (bad_mask_some cap r g valid zero m h).2
    have sep : Frequency.separate cap r m=none := by simpa [offer,h] using found
    exact False.elim (no ((Frequency.separate_exact cap r m valid).mp sep))

theorem offer_some (cap : Nat) (r : TallyRow) (g : Equations) (valid : TallyProject.Valid cap r)
    (zero : Homogeneous g) (f : Mask) (found : offer cap r g=some f) :
    (∃ m : Mask,g.Holds m.contains ∧ ¬ (equation f).Holds m.contains) ∧
    (∀ n : Mask,Stable r n→(equation f).Holds n.contains) ∧ f⊆TallyProject.names r.1 ∧ f.Nodup := by
  obtain ⟨m,hit,sep⟩ := Option.bind_eq_some_iff.mp found
  have candidate := (bad_mask_some cap r g valid zero m hit).1
  obtain ⟨excluded,respected⟩ := Frequency.separates_all_periods cap r m f valid sep
  refine ⟨⟨m,candidate,fun fit=>Bool.noConfusion ((parity_equation f m).mp fit |>.symm.trans excluded)⟩,
    fun n stable=>(parity_equation f n).mpr (respected n stable),?_⟩
  unfold Frequency.separate at sep
  split at sep
  · contradiction
  · obtain rfl := Option.some.inj sep
    exact ⟨Frequency.seek_scope _ _ _ _ _,Frequency.seek_nodup _ _ _ _ _ valid.1⟩

def step (cap : Nat) (r : TallyRow) (g : Equations) : Equations :=
  match offer cap r g with
  | none=>g
  | some f=>equation f::g

theorem step_sound (cap : Nat) (r : TallyRow) (g : Equations) (valid : TallyProject.Valid cap r)
    (zero : Homogeneous g) (n : Mask) (known : g.Holds n.contains) (stable : Stable r n) :
    (step cap r g).Holds n.contains := by
  cases found : offer cap r g with
  | none => simpa [step,found] using known
  | some f =>
    have fit := (offer_some cap r g valid zero f found).2.1 n stable
    simpa [step,found,AffineSystem.Holds] using And.intro fit known

theorem step_changed (cap : Nat) (r : TallyRow) (g : Equations) (valid : TallyProject.Valid cap r)
    (zero : Homogeneous g) (m : Mask) (fit : g.Holds m.contains) (notPeriod : ¬Stable r m) :
    ∃ f,step cap r g=equation f::g ∧ ∃ n : Mask,g.Holds n.contains ∧ ¬(equation f).Holds n.contains := by
  cases found : offer cap r g with
  | none => exact False.elim (notPeriod (offer_none cap r g valid zero found m fit))
  | some f => exact ⟨f,by simp [step,found],(offer_some cap r g valid zero f found).1⟩

#print axioms generator_model
#print axioms combine_contains
#print axioms represent_exact
#print axioms generators_suffice
#print axioms bad_mask_none
#print axioms bad_mask_some
#print axioms parity_equation
#print axioms offer_none
#print axioms offer_some
#print axioms step_sound
#print axioms step_changed

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn

