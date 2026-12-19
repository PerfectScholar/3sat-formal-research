import ResidualScopeGuardWitnessPropagationPrivateSplitJointShort

/-! Remove whole signed support groups at a private variable. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Peel

open Cslib.Logic.PL
open NAE (Hypergraph Agrees degree)
open DistinctSupports (support support_mem)

set_option maxHeartbeats 1050000

def RowGood (r : Clause Nat) : Prop := 2 ≤ (support r).card ∧ ∃ s : Bool, ∀ l ∈ r, l.2 = s
def Good (f : CNF Nat) : Prop := ∀ r ∈ f, RowGood r

def rowCheck (r : Clause Nat) : Bool :=
  r.any fun l => (r.any fun q => l.1 != q.1) && (r.all fun q => q.2 == l.2)

def oneSupport (p : (CNF Nat × Clause Nat) × Nat) : Bool := p.1.1.all fun q =>
  !(containsName (q,p.2)) || equalNames (q,p.1.2)

def leaf (p : CNF Nat × Clause Nat) : Bool := p.2.any fun l => oneSupport (p,l.1)
def pick (f : CNF Nat) : Option (Clause Nat) := f.find? fun r => leaf (f,r)
def erase (p : CNF Nat × Clause Nat) : CNF Nat := p.1.filter fun r => !(equalNames (r,p.2))
def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun r => erase (f,r))
def core (f : CNF Nat) : CNF Nat := step^[f.length] f

def Closed (es : Hypergraph) : Prop := ∀ e ∈ es, ∀ v ∈ e, degree es v ≠ 1

theorem rowCheck_exact (r : Clause Nat) : rowCheck r = true ↔ RowGood r := by
  simp only [rowCheck,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,RowGood]
  constructor
  · rintro ⟨l,used,⟨q,hq,diff⟩,sign⟩
    exact ⟨Finset.one_lt_card.mpr ⟨l.1,support_mem.mpr ⟨l,used,rfl⟩,q.1,support_mem.mpr ⟨q,hq,rfl⟩,diff⟩,l.2,sign⟩
  · rintro ⟨two,s,uniform⟩
    obtain ⟨v,hv,w,hw,diff⟩ := Finset.one_lt_card.mp two
    obtain ⟨l,hl,lv⟩ := support_mem.mp hv
    obtain ⟨q,hq,qw⟩ := support_mem.mp hw
    refine ⟨l,hl,⟨q,hq,by simpa [lv,qw] using diff⟩,?_⟩
    exact fun p hp => (uniform p hp).trans (uniform l hl).symm

theorem leaf_exact {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) :
    leaf (f,r) = true ↔ ∃ v ∈ support r, degree (patch f) v = 1 := by
  constructor
  · intro yes
    obtain ⟨l,hl,unique⟩ := List.any_eq_true.mp yes
    have here : support r ∈ patch f := mem_patch.mpr ⟨r,used,rfl⟩
    have touches : l.1 ∈ support r := support_mem.mpr ⟨l,hl,rfl⟩
    have only : (patch f).filter (fun e => l.1 ∈ e) = {support r} := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨he,atName⟩
        obtain ⟨q,hq,rfl⟩ := mem_patch.mp he
        have check := List.all_eq_true.mp unique q hq
        have hit := (containsName_exact q l.1).mpr atName
        exact (equalNames_exact q r).mp (by simpa [hit] using check)
      · rintro rfl
        exact ⟨here,touches⟩
    exact ⟨l.1,touches,by simp [degree,only]⟩
  · rintro ⟨v,hv,one⟩
    obtain ⟨l,hl,lv⟩ := support_mem.mp hv
    apply List.any_eq_true.mpr
    refine ⟨l,hl,List.all_eq_true.mpr ?_⟩
    intro q hq
    cases hit : containsName (q,l.1)
    · simp
    · have same : support q = support r := by
        by_contra different
        have off := NAE.leaf_occurs_once (mem_patch.mpr ⟨r,used,rfl⟩) hv one _
          (Finset.mem_erase.mpr ⟨different,mem_patch.mpr ⟨q,hq,rfl⟩⟩)
        exact off (lv ▸ (containsName_exact q l.1).mp hit)
      simp [(equalNames_exact q r).mpr same]

theorem pick_none {f : CNF Nat} : pick f = none ↔ Closed (patch f) := by
  rw [pick,List.find?_eq_none]
  constructor
  · intro missing e he v hv one
    obtain ⟨r,hr,rfl⟩ := mem_patch.mp he
    have yes := (leaf_exact hr).mpr ⟨v,hv,one⟩
    have no := missing r hr
    simp [yes] at no
  · intro done r used yes
    obtain ⟨v,hv,one⟩ := (leaf_exact used).mp yes
    exact done (support r) (mem_patch.mpr ⟨r,used,rfl⟩) v hv one

theorem erase_spec (f : CNF Nat) (r : Clause Nat) : erase (f,r) = f.filter fun q => decide (support q ≠ support r) := by
  apply List.filter_congr
  intro q _
  apply Bool.eq_iff_iff.mpr
  change (!(equalNames (q,r))) = true ↔ decide (support q ≠ support r) = true
  rw [Bool.not_eq_true',decide_eq_true_eq]
  exact Bool.eq_false_iff.trans (not_congr (equalNames_exact q r))

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := by
  cases h : pick f <;> simp only [step,h,Option.elim_none,Option.elim_some]
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem step_decreases {f : CNF Nat} {r : Clause Nat} (found : pick f = some r) : (step f).length < f.length := by
  have used := List.mem_of_find?_eq_some found
  rw [step,found,Option.elim_some,erase_spec]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨r,used,by simp⟩

private theorem repeat_stays {f : CNF Nat} (no : pick f = none) (n : Nat) : step^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [step,no]

theorem repeat_terminal {f : CNF Nat} (n : Nat) (fuel : f.length ≤ n) : pick (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    obtain rfl : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | succ n ih =>
    cases found : pick f with
    | none => rw [repeat_stays found,found]
    | some r =>
      rw [Function.iterate_succ_apply]
      exact ih (by have shrink := step_decreases found; omega)

theorem core_closed (f : CNF Nat) : Closed (patch (core f)) := pick_none.mp (repeat_terminal _ le_rfl)

theorem repeat_sublist (f : CNF Nat) (n : Nat) : (step^[n] f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih

theorem core_sublist (f : CNF Nat) : (core f).Sublist f := repeat_sublist ..

theorem step_sat {f : CNF Nat} (good : Good f) : (step f).Satisfiable ↔ f.Satisfiable := by
  refine ⟨?_,?_⟩
  · cases found : pick f with
    | none => simp [step,found]
    | some r =>
      intro sat
      have used : r ∈ f := List.mem_of_find?_eq_some found
      obtain ⟨v,hv,one⟩ := (leaf_exact used).mp (List.find?_some (p := fun r => leaf (f,r)) found)
      have supportKnown : support r ∈ patch f := mem_patch.mpr ⟨r,used,rfl⟩
      have cover : Covers f (patch f) := fun q hq => ⟨mem_patch.mpr ⟨q,hq,rfl⟩,(good q hq).2⟩
      obtain ⟨a,ha⟩ := sat
      have model : CNF.eval a (f.filter fun q => decide (support q ≠ support r)) = true := by
        simpa only [step,found,Option.elim_some,erase_spec] using ha
      obtain ⟨b,_,yes⟩ := Short.extend_after_leaf_of_two (a := a) (s := ∅) cover (good r used).1 supportKnown
        hv (by simp) one ⟨a,by simp [Agrees],model⟩
      exact ⟨b,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp yes r ((step_sublist f).subset used)⟩

theorem core_sat {f : CNF Nat} (good : Good f) : (core f).Satisfiable ↔ f.Satisfiable := by
  have loop (n : Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_sat (fun r hr => good r ((repeat_sublist f n).subset hr))).trans ih
  exact loop _

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Peel
