import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPairScope
import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundlePairScope

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair.Search

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open Gram (Weight)
open TallyBank (ValidState)
open TallyBank.Closure (rank labels)
set_option maxHeartbeats 2200000

abbrev Ticket := Bundle.Pair.Ticket

/-- Only labels required by the surrounding bank are retained. In particular,
    the old scan over the proportional classes of hidden labels is unnecessary
    for this projector, which can handle both private tally directions. The
    third field merely supplies the existing two-row installation interface. -/
def interface (s : TallyState) (t : Ticket) : List Nat := Bundle.Pair.exterior s t.1 t.2.1

def tickets (s : TallyState) : List Ticket :=
  s.2.flatMap fun r=>s.2.map fun q=>(r,q,0)

def trial (cap : Nat) (s : TallyState) (t : Ticket) : Option TallyState :=
  if Bundle.Pair.legal s t then
    (JointPair.reduce cap (interface s t) t.1 t.2.1).bind fun q=>
      let out := Bundle.Pair.install s t q
      if rank out.2<rank s.2 then some out else none
  else none

def choose (cap : Nat) (s : TallyState) : Option TallyState := (tickets s).findSome? (trial cap s)

theorem exterior_subset (s : TallyState) (t : Ticket) :
    Bundle.Pair.exterior s t.1 t.2.1⊆interface s t := fun _ h=>h

theorem trial_data (cap : Nat) (s : TallyState) (t : Ticket) (out : TallyState) (hit : trial cap s t=some out) :
    ∃ r : TallyRow,Bundle.Pair.legal s t=true ∧ JointPair.reduce cap (interface s t) t.1 t.2.1=some r ∧
      Bundle.Pair.install s t r=out ∧ rank out.2<rank s.2 := by
  by_cases good : Bundle.Pair.legal s t=true
  · cases localHit : JointPair.reduce cap (interface s t) t.1 t.2.1 with
    | none => simp [trial,good,localHit] at hit
    | some r =>
      by_cases small : rank (Bundle.Pair.install s t r).2<rank s.2
      · have eq : Bundle.Pair.install s t r=out := by
          simpa only [trial,ite_eq_left good,localHit,Option.bind_some,ite_eq_left small,Option.some.injEq] using hit
        exact ⟨r,good,rfl,eq,eq ▸ small⟩
      · simp [trial,good,localHit,small] at hit
  · simp [trial,good] at hit

theorem install_exact (cap : Nat) (s : TallyState) (t : Ticket) (q : TallyRow) (valid : ValidState cap s)
    (good : Bundle.Pair.legal s t=true) (hit : JointPair.reduce cap (interface s t) t.1 t.2.1=some q) :
    (∃ a,Direction.Models (Bundle.Pair.install s t q) a)↔∃ a,Direction.Models s a := by
  let p := t
  have legalData := (Bundle.Pair.legal_exact s p).mp good
  have rValid := valid p.1 legalData.1
  have qValid := valid p.2.1 legalData.2.1
  have scope := exterior_subset s t
  constructor
  · rintro ⟨a,fit⟩
    have fitQ := fit.2 q List.mem_cons_self
    obtain ⟨b,same,h1,h2⟩ := (JointPair.reduce_exact cap (interface s t) p.1 p.2.1 q rValid qValid hit a).mpr fitQ
    refine ⟨b,⟨?_,?_⟩⟩
    · intro e em
      have old := fit.1 e em
      have eq : e.vars.map b=e.vars.map a := by
        apply List.map_congr_left
        intro x xm
        exact same x (scope (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,em,xm⟩)))
      unfold AffineEquation.Holds at old ⊢
      rwa [eq]
    · intro r rm
      by_cases one : r=p.1
      · subst r; exact h1
      · by_cases two : r=p.2.1
        · subst r; exact h2
        · have present := (Bundle.Pair.rest_mem s p.1 p.2.1 r).mpr ⟨rm,one,two⟩
          have old := fit.2 r (List.mem_cons_of_mem _ present)
          have agree (w : Weight) (wm : w∈r.1) : b w.1=a w.1 :=
            same _ (scope (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,present,List.mem_map_of_mem wm⟩)))
          unfold Direction.Holds at old ⊢
          rwa [TallyProject.read_agree b a r.1 agree]
  · rintro ⟨a,fit⟩
    refine ⟨a,⟨fit.1,?_⟩⟩
    intro r rm
    rcases List.mem_cons.mp rm with same|tail
    · subst r
      apply (JointPair.reduce_exact cap (interface s t) p.1 p.2.1 q rValid qValid hit a).mp
      exact ⟨a,fun _ _=>rfl,fit.2 _ legalData.1,fit.2 _ legalData.2.1⟩
    · exact fit.2 r ((Bundle.Pair.rest_mem s p.1 p.2.1 r).mp tail).1

theorem choose_exact (cap : Nat) (s out : TallyState) (valid : ValidState cap s) (hit : choose cap s=some out) :
    (∃ a,Direction.Models out a)↔∃ a,Direction.Models s a := by
  obtain ⟨t,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨q,good,localHit,eq,_⟩ := trial_data cap s t out found
  rw [←eq]
  exact install_exact cap s t q valid good localHit

theorem choose_decreases (cap : Nat) (s out : TallyState) (hit : choose cap s=some out) : rank out.2<rank s.2 := by
  obtain ⟨t,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨_,_,_,_,small⟩ := trial_data cap s t out found
  exact small

theorem choose_resource (cap : Nat) (s out : TallyState) (valid : ValidState cap s) (hit : choose cap s=some out) :
    ValidState cap out ∧ labels out⊆labels s ∧ out.1=s.1 ∧
      (∀ r∈out.2,r∈s.2 ∨ (r.2.length≤2*cap+1 ∧ ∀ z∈r.2,|z|≤(cap:Int))) := by
  obtain ⟨t,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨q,good,h,eq,_⟩ := trial_data cap s t out found
  have lm := (Bundle.Pair.legal_exact s t).mp good
  have safe := reduce_safe cap (interface s t) t.1 t.2.1 q (valid _ lm.1) (valid _ lm.2.1) h
  rw [←eq]
  refine ⟨?_,?_,rfl,?_⟩
  · intro r rm
    rcases List.mem_cons.mp rm with same|tail
    · subst r; exact safe.1
    · exact valid r ((Bundle.Pair.rest_mem s _ _ r).mp tail).1
  · intro x xm
    obtain ⟨r,rm,xv⟩ := List.mem_flatMap.mp xm
    rcases List.mem_cons.mp rm with same|tail
    · subst r
      rcases List.mem_append.mp (safe.2.1 xv) with a|b
      · exact List.mem_flatMap.mpr ⟨t.1,lm.1,a⟩
      · exact List.mem_flatMap.mpr ⟨t.2.1,lm.2.1,b⟩
    · exact List.mem_flatMap.mpr ⟨r,(Bundle.Pair.rest_mem s _ _ r).mp tail |>.1,xv⟩
  · intro r rm
    rcases List.mem_cons.mp rm with same|tail
    · subst r; exact Or.inr safe.2.2
    · exact Or.inl ((Bundle.Pair.rest_mem s _ _ r).mp tail).1

#print axioms install_exact
#print axioms choose_exact
#print axioms choose_decreases
#print axioms choose_resource

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair.Search
