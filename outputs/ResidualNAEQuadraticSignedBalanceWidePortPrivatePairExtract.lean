import ResidualNAEQuadraticSignedBalanceWidePortPrivatePairs
import ResidualPhaseRelayReorderNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.ProjectionWidth
open BoundaryAgreement (support)
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

abbrev Split := Vertices×Vertices
abbrev State := Equations×Balances
abbrev Report := Vertices×Option Split

def names (hs : Vertices) : List Nat := hs.map Prod.fst

def eligible (outside : List Nat) (r : Vertices) (l : Vertex) : Bool :=
  !outside.contains l.1 && (r.count l==2) && ((names r).count l.1==2)

def candidate (outside : List Nat) (r : Vertices) : Split :=
  (r.filter (fun l=> !eligible outside r l),(r.filter (eligible outside r)).dedup)

def Certified (outside : List Nat) (r : Vertices) (p : Split) : Prop :=
  r.Perm (p.1++p.2++p.2) ∧ (names p.2).Nodup ∧
    (∀ l∈p.1,l.1∉names p.2) ∧ (∀ x∈names p.2,x∉outside) ∧
    p.1.length%2=0 ∧ p.1.length/2≤p.2.length+1

def check (outside : List Nat) (r : Vertices) (p : Split) : Bool :=
  RelayReorder.sameRow r (p.1++p.2++p.2) &&
    ((names p.2).dedup==names p.2) &&
    p.1.all (fun l=>decide (l.1∉names p.2)) &&
    (names p.2).all (fun x=>decide (x∉outside)) &&
    decide (p.1.length%2=0) && decide (p.1.length/2≤p.2.length+1)

theorem check_correct (outside : List Nat) (r : Vertices) (p : Split) :
    check outside r p=true↔Certified outside r p := by
  simp only [check,Certified,Bool.and_eq_true_iff,RelayReorder.sameRow_iff,beq_iff_eq,
    List.dedup_eq_self,List.all_eq_true,decide_eq_true_eq,and_assoc]

def detect (outside : List Nat) (r : Vertices) : Option Split :=
  let p := candidate outside r
  if check outside r p then some p else none

theorem detect_certified (outside : List Nat) (r : Vertices) (p : Split)
    (hit : detect outside r=some p) : Certified outside r p := by
  by_cases h : check outside r (candidate outside r)=true
  · have eq : candidate outside r=p := by simpa [detect,h] using hit
    exact eq ▸ (check_correct outside r _).mp h
  · simp [detect,h] at hit

def exterior (s : State) (r : Vertices) : List Nat :=
  XORSAT.labels s.1++support (s.2.filter fun q=>q != r)

def inspect (s : State) (r : Vertices) : Option Split := detect (exterior s r) r

def privateNames (s : State) (r : Vertices) : List Nat :=
  match inspect s r with
  | none => []
  | some p => names p.2

def reports (s : State) : List Report := s.2.map fun r=>(r,inspect s r)

def known (rs : List Report) : Equations :=
  ((rs.filter fun r=>r.2.isSome).map fun q=>equation (q.2.getD ([],[])).1 (q.2.getD ([],[])).2)

def kept (rs : List Report) : Balances :=
  (rs.filter fun r=>r.2.isNone).map Prod.fst

def reduce (s : State) : State :=
  let rs := reports s
  (s.1++known rs,kept rs)

def Models (s : State) (a : Nat→Bool) : Prop := s.1.Holds a ∧ HoldsBalances a s.2

theorem inspect_certified (s : State) (r : Vertices) (p : Split) (hit : inspect s r=some p) :
    Certified (exterior s r) r p := detect_certified _ _ _ hit

theorem known_mem (s : State) (e : Eqn) :
    e∈known (reports s)↔∃ r∈s.2,∃ p,inspect s r=some p ∧ equation p.1 p.2=e := by
  constructor
  · intro h
    obtain ⟨q,qm,eq⟩ := List.mem_map.mp h
    obtain ⟨raw,yes⟩ := List.mem_filter.mp qm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp raw
    cases hit : inspect s r with
    | none => simp [hit] at yes
    | some p => exact ⟨r,rm,p,hit,by simpa [hit] using eq⟩
  · rintro ⟨r,rm,p,hit,rfl⟩
    exact List.mem_map.mpr ⟨(r,inspect s r),List.mem_filter.mpr
      ⟨List.mem_map_of_mem rm,by simp [hit]⟩,by simp [hit]⟩

theorem kept_mem (s : State) (r : Vertices) :
    r∈kept (reports s)↔r∈s.2 ∧ inspect s r=none := by
  constructor
  · intro h
    obtain ⟨q,qm,eq⟩ := List.mem_map.mp h
    obtain ⟨raw,no⟩ := List.mem_filter.mp qm
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp raw
    subst r
    exact ⟨vm,by simpa using no⟩
  · rintro ⟨rm,hit⟩
    exact List.mem_map.mpr ⟨(r,inspect s r),List.mem_filter.mpr
      ⟨List.mem_map_of_mem rm,by simp [hit]⟩,rfl⟩

theorem private_quiet (s : State) (r : Vertices) (x : Nat) (xm : x∈privateNames s r) :
    x∉exterior s r := by
  cases h : inspect s r with
  | none => simp [privateNames,h] at xm
  | some p =>
    have shape := inspect_certified s r p h
    exact shape.2.2.2.1 x (by simpa [privateNames,h] using xm)

theorem private_occurs (s : State) (r : Vertices) (x : Nat) (xm : x∈privateNames s r) :
    x∈names r := by
  cases h : inspect s r with
  | none => simp [privateNames,h] at xm
  | some p =>
    have shape := inspect_certified s r p h
    have m : x∈names p.2 := by simpa [privateNames,h] using xm
    obtain ⟨l,lm,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (shape.1.mem_iff.mpr
      (List.mem_append_right _ lm))

theorem unique_owner (s : State) (r q : Vertices) (qm : q∈s.2) (x : Nat)
    (xm : x∈privateNames s r) (xq : x∈names q) : r=q := by
  by_contra ne
  have qne : q≠r := fun eq=>ne eq.symm
  have present : q∈s.2.filter (fun t=>t != r) := List.mem_filter.mpr ⟨qm,by simp [qne]⟩
  exact private_quiet s r x xm (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨q,present,xq⟩))

theorem private_off_equations (s : State) (r : Vertices) (x : Nat) (xm : x∈privateNames s r) :
    x∉XORSAT.labels s.1 :=
  fun live=>private_quiet s r x xm (List.mem_append_left _ live)

theorem forward (s : State) (a : Nat→Bool) (fit : Models s a) : Models (reduce s) a := by
  refine ⟨?_,?_⟩
  · intro e em
    rcases List.mem_append.mp em with prior|new
    · exact fit.1 e prior
    · obtain ⟨r,rm,p,hit,rfl⟩ := (known_mem s e).mp new
      have ⟨shape,distinct,apart,_,even,room⟩ := inspect_certified s r p hit
      exact (local_exact r p.1 p.2 a shape distinct apart even room).mp ⟨a,fun _ _=>rfl,fit.2 r rm⟩
  · intro r rm
    exact fit.2 r ((kept_mem s r).mp rm).1

theorem local_models (s : State) (a : Nat→Bool) (fit : Models (reduce s) a) (r : Vertices) (rm : r∈s.2) :
    ∃ b : Nat→Bool,(∀ x∉privateNames s r,b x=a x) ∧ |tally b r|≤1 := by
  cases hit : inspect s r with
  | none => exact ⟨a,fun _ _=>rfl,fit.2 r ((kept_mem s r).mpr ⟨rm,hit⟩)⟩
  | some p =>
    have ⟨shape,distinct,apart,_,even,room⟩ := inspect_certified s r p hit
    have he := fit.1 (equation p.1 p.2) (List.mem_append_right _
      ((known_mem s _).mpr ⟨r,rm,p,hit,rfl⟩))
    simpa only [privateNames,hit,names] using
      (local_exact r p.1 p.2 a shape distinct apart even room).mpr he

theorem reconstruct (s : State) (a : Nat→Bool) (fit : Models (reduce s) a) :
    ∃ b : Nat→Bool,Models s b ∧ (∀ x,(∀ r∈s.2,x∉privateNames s r)→b x=a x) := by
  classical
  let chosen (r : Vertices) : Nat→Bool :=
    if rm : r∈s.2 then Classical.choose (local_models s a fit r rm) else a
  have chosen_fit (r : Vertices) (rm : r∈s.2) :
      (∀ x∉privateNames s r,chosen r x=a x) ∧ |tally (chosen r) r|≤1 := by
    simpa [chosen,rm] using Classical.choose_spec (local_models s a fit r rm)
  let owner (x : Nat) := s.2.find? (fun r=>(privateNames s r).contains x)
  let out (x : Nat) := (owner x).elim (a x) (fun r=>chosen r x)
  have owns (x : Nat) (r : Vertices) (rm : r∈s.2) (privateX : x∈privateNames s r) :
      owner x=some r := by
    cases h : owner x with
    | none =>
      have impossible := List.find?_eq_none.mp h r rm
      rw [List.contains_iff_mem.mpr privateX] at impossible
      contradiction
    | some q =>
      have qm : q∈s.2 := List.mem_of_find?_eq_some h
      have xq : x∈privateNames s q := List.contains_iff_mem.mp (List.find?_some (p:=fun r=>(privateNames s r).contains x) h)
      have equal := unique_owner s q r rm x xq (private_occurs s r x privateX)
      rw [equal]
  have no_owner (x : Nat) (off : ∀ r∈s.2,x∉privateNames s r) : out x=a x := by
    cases h : owner x with
    | none => simp [out,h]
    | some r =>
      have rm : r∈s.2 := List.mem_of_find?_eq_some h
      have xm : x∈privateNames s r := List.contains_iff_mem.mp (List.find?_some (p:=fun r=>(privateNames s r).contains x) h)
      exact (off r rm xm).elim
  refine ⟨out,⟨?_,?_⟩,no_owner⟩
  · intro e em
    have old : e.Holds a := fit.1 e (List.mem_append_left _ em)
    have same : e.vars.map out=e.vars.map a := by
      apply List.map_congr_left
      intro x xm
      apply no_owner
      intro r _ privateX
      exact private_off_equations s r x privateX (XORSAT.mem_labels.mpr ⟨e,em,xm⟩)
    unfold AffineEquation.Holds at old ⊢
    rwa [same]
  · intro r rm
    have agreed (l : Vertex) (lm : l∈r) : out l.1=chosen r l.1 := by
      by_cases priv : l.1∈privateNames s r
      · simp [out,owns l.1 r rm priv]
      · rw [no_owner l.1 (fun q _ xq=>by
          have eq := unique_owner s q r rm l.1 xq (List.mem_map_of_mem lm)
          exact priv (eq ▸ xq))]
        exact ((chosen_fit r rm).1 l.1 priv).symm
    rw [Components.tally_agree out (chosen r) r agreed]
    exact (chosen_fit r rm).2

theorem reduce_sat (s : State) :
    (∃ a : Nat→Bool,Models (reduce s) a)↔∃ a : Nat→Bool,Models s a := by
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨b,yes,_⟩ := reconstruct s a fit
    exact ⟨b,yes⟩
  · rintro ⟨a,fit⟩
    exact ⟨a,forward s a fit⟩

#print axioms detect_certified
#print axioms unique_owner
#print axioms forward
#print axioms reconstruct
#print axioms reduce_sat

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract
