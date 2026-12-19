import ResidualColourNeighbourhoodBoundaryNAECappedCutErasure

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.GuidedAutarky

open Cslib.Logic.PL Cslib.Complexity
open RetainedBoundary (Boundary merge)
open TwoTerminal (localRows outsideRows mem_local)
open PrefixAutarky (Neutral touches_iff mix_congr)

set_option maxRecDepth 21000
set_option maxHeartbeats 5200000

abbrev Names := List Nat

def read (guide : Names) (x : Nat) : Bool := guide.contains x

def project (h : Names) (r : Row) : Row := r.filter (fun l => h.contains l.1)

def pass (guide h : Names) (r : Row) : Bool :=
  let inside := project h r
  inside.eval (read guide) && inside.eval (fun x => !(read guide x))

def Safe (f : Formula) (guide h : Names) : Prop := ∀ r ∈ localRows f h, Mix (read guide) (project h r)

def badRows (f : Formula) (guide h : Names) : Formula :=
  (localRows f h).filter (fun r => !(pass guide h r))

def trim (f : Formula) (guide h : Names) : Names :=
  h.filter (fun x => !((badRows f guide h).vars.contains x))

def mask (f : Formula) (guide : Names) : Names :=
  (trim f guide)^[f.distinctVars.length] f.distinctVars

def reduce (f : Formula) (guide : Names) : Formula := outsideRows f (mask f guide)

theorem mem_project {h : Names} {r : Row} {l : Lit} : l ∈ project h r ↔ l ∈ r ∧ l.1 ∈ h := by
  simp only [project,List.mem_filter,List.contains_iff_mem]

theorem grows_mix {a : Nat → Bool} {r s : Row} (subset : r ⊆ s) (good : Mix a r) : Mix a s := by
  obtain ⟨⟨l,hl,on⟩,⟨k,hk,off⟩⟩ := (AffineSubsumption.mix_literals ..).mp good
  exact (AffineSubsumption.mix_literals ..).mpr ⟨⟨l,subset hl,on⟩,⟨k,subset hk,off⟩⟩

theorem pass_exact (guide h : Names) (r : Row) : pass guide h r = true ↔ Mix (read guide) (project h r) := by
  simp only [pass,Mix,Bool.and_eq_true]

theorem safe_neutral {f : Formula} {guide h : Names} (safe : Safe f guide h) : Neutral f h := by
  refine ⟨read guide,fun a => (models_iff ..).mpr ?_⟩
  intro r seen
  have equal (l : Lit) (inside : l ∈ project h r) : merge h a (read guide) l.1 = read guide l.1 := by
    simp [merge,(mem_project.mp inside).2]
  exact grows_mix (fun _ hl => (mem_project.mp hl).1) ((mix_congr equal).mpr (safe r seen))

/-- On positive rows, all-false and all-true exterior assignments force opposite witnesses inside. -/
theorem positive_neutral_witness {f : Formula} {h : Names}
    (positive : OneSAT.positiveCheck f = true) (neutral : Neutral f h) :
    ∃ a : Nat → Bool, ∀ r ∈ localRows f h, Mix a (project h r) := by
  obtain ⟨a,good⟩ := neutral
  refine ⟨a,?_⟩
  intro r seen
  have raw : r ∈ f := (mem_local.mp seen).1
  have signs := (OneSAT.positiveCheck_iff f).mp positive r raw
  have witnesses (b : Bool) :
      ∃ l ∈ project h r, l.eval a = b := by
    have row := (models_iff ..).mp (good (fun _ => !b)) r seen
    have both := (AffineSubsumption.mix_literals ..).mp row
    have chosen : ∃ l ∈ r, l.eval (merge h (fun _ => !b) a) = b := by
      cases b
      · exact both.2
      · exact both.1
    obtain ⟨l,used,value⟩ := chosen
    have inside : l.1 ∈ h := by
      by_contra off
      have sign := signs l used
      cases b <;> simp [merge,Literal.eval,sign,off] at value
    exact ⟨l,mem_project.mpr ⟨used,inside⟩,by simpa [Literal.eval,merge,inside] using value⟩
  exact (AffineSubsumption.mix_literals ..).mpr ⟨witnesses true,witnesses false⟩

theorem trim_sublist (f : Formula) (guide h : Names) : (trim f guide h).Sublist h :=
  List.filter_sublist

theorem trim_retains {f : Formula} {guide s h : Names}
    (safe : Safe f guide s) (included : s ⊆ h) : s ⊆ trim f guide h := by
  intro x inScope
  apply List.mem_filter.mpr
  refine ⟨included inScope,?_⟩
  have clean : x ∉ (badRows f guide h).vars := by
    intro bad
    obtain ⟨r,flag,signed,hit⟩ := CNF.mem_vars.mp bad
    have localRow := mem_local.mpr ⟨(mem_local.mp (List.mem_filter.mp flag).1).1,
      (x,signed),hit,inScope⟩
    have sub : project s r ⊆ project h r := by
      intro l member
      obtain ⟨used,active⟩ := mem_project.mp member
      exact mem_project.mpr ⟨used,included active⟩
    have passRow := (pass_exact ..).mpr (grows_mix sub (safe r localRow))
    have fail := (List.mem_filter.mp flag).2
    simp [passRow] at fail
  simpa using clean

theorem trim_fixed_safe {f : Formula} {guide h : Names} (fixed : trim f guide h = h) : Safe f guide h := by
  intro r used
  apply (pass_exact ..).mp
  by_contra notPass
  have bad : r ∈ badRows f guide h := List.mem_filter.mpr ⟨used,by simp [Bool.eq_false_of_not_eq_true notPass]⟩
  obtain ⟨_,l,live,inside⟩ := mem_local.mp used
  have named : l.1 ∈ (badRows f guide h).vars :=
    CNF.mem_vars.mpr ⟨r,bad,l.2,l.eta ▸ live⟩
  have kept : l.1 ∈ trim f guide h := by rw [fixed]; exact inside
  have yes := (List.mem_filter.mp kept).2
  simp [named] at yes

theorem trim_iterate_fixed (f : Formula) (guide h : Names) (n : Nat) (enough : h.length ≤ n) :
    trim f guide ((trim f guide)^[n] h) = (trim f guide)^[n] h := by
  induction n generalizing h with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (by omega : h.length = 0)
    rfl
  | succ n ih =>
    by_cases fixed : trim f guide h = h
    · simpa [Function.iterate_fixed fixed] using fixed
    · have sub := trim_sublist f guide h
      have less : (trim f guide h).length < h.length :=
        lt_of_le_of_ne sub.length_le (fun eq => fixed (sub.eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem mask_safe (f : Formula) (guide : Names) : Safe f guide (mask f guide) :=
  trim_fixed_safe (trim_iterate_fixed f guide _ _ le_rfl)

theorem mask_largest {f : Formula} {guide h : Names} (safe : Safe f guide h)
    (live : h ⊆ f.distinctVars) : h ⊆ mask f guide := by
  have all (n : Nat) : h ⊆ (trim f guide)^[n] f.distinctVars := by
    induction n with
    | zero => exact live
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact trim_retains safe ih
  exact all _

theorem reduce_projects (f : Formula) (guide : Names) (a : Nat → Bool) :
    (reduce f guide).evalNAE a = true ↔ Boundary f (mask f guide) a :=
  PrefixAutarky.erase_projects (safe_neutral (mask_safe f guide)) a

theorem reduce_sat (f : Formula) (guide : Names) :
    (reduce f guide).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,valid,_⟩ := (reduce_projects f guide a).mp yes
    exact ⟨b,valid⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(reduce_projects f guide a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

theorem reduce_empty_iff (f : Formula) (guide : Names) :
    reduce f guide = [] ↔ f.evalNAE (read guide) = true := by
  constructor
  · intro erased
    apply (models_iff ..).mpr
    intro r seen
    by_cases touch : TwoTerminal.touches (mask f guide) r = true
    · exact grows_mix (fun _ hl => (mem_project.mp hl).1)
        (mask_safe f guide r (List.mem_filter.mpr ⟨seen,touch⟩))
    · have remains : r ∈ reduce f guide :=
        TwoTerminal.mem_outside.mpr ⟨seen,fun l hl hit => touch (touches_iff.mpr ⟨l,hl,hit⟩)⟩
      rw [erased] at remains
      exact (List.not_mem_nil remains).elim
  · intro model
    have every (r : Row) (seen : r ∈ f) (l : Lit) (live : l ∈ r) :
        l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,seen,l.2,l.eta ▸ live⟩)
    have safe : Safe f guide f.distinctVars := by
      intro r used
      have seen := (mem_local.mp used).1
      have same : project f.distinctVars r = r :=
        List.filter_eq_self.mpr (fun l live => List.contains_iff_mem.mpr (every r seen l live))
      rw [same]
      exact (models_iff ..).mp model r seen
    have all := mask_largest safe (fun _ hl => hl)
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r left
    obtain ⟨seen,off⟩ := TwoTerminal.mem_outside.mp left
    obtain ⟨⟨l,live,_⟩,_⟩ := (AffineSubsumption.mix_literals ..).mp ((models_iff ..).mp model r seen)
    exact off l live (all (every r seen l live))

#print axioms positive_neutral_witness
#print axioms mask_safe
#print axioms mask_largest
#print axioms reduce_projects
#print axioms reduce_sat
#print axioms reduce_empty_iff

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.GuidedAutarky
