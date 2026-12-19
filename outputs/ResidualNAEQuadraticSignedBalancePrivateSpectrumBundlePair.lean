import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundle
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankClosureRun

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Pair

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open TallyBank.Closure (rank)
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

abbrev Ticket := TallyRow×TallyRow×Nat

def namesOf (r : TallyRow) : List Nat := TallyProject.names r.1

def rest (s : TallyState) (r q : TallyRow) : TallyRows :=
  s.2.filter fun t=>t != r && t != q

def exterior (s : TallyState) (r q : TallyRow) : List Nat :=
  XORSAT.labels s.1++(rest s r q).flatMap namesOf

def pairNames (r q : TallyRow) : List Nat := (namesOf r++namesOf q).dedup

def coefficient (r : TallyRow) (x : Nat) : Int :=
  ((r.1.filter fun p=>p.1==x).map Prod.snd).sum

def sameColumn (r q : TallyRow) (x y : Nat) : Bool :=
  coefficient r x*coefficient q y==coefficient q x*coefficient r y

def hiddenGroup (s : TallyState) (t : Ticket) : List Nat :=
  (pairNames t.1 t.2.1).filter fun y=> !(exterior s t.1 t.2.1).contains y && sameColumn t.1 t.2.1 t.2.2 y

def interface (s : TallyState) (t : Ticket) : List Nat :=
  exterior s t.1 t.2.1++(pairNames t.1 t.2.1).filter fun y=> !(hiddenGroup s t).contains y

def tickets (s : TallyState) : List Ticket :=
  s.2.flatMap fun r=>s.2.flatMap fun q=>(pairNames r q).map fun x=>(r,q,x)

def legal (s : TallyState) (t : Ticket) : Bool :=
  s.2.contains t.1 && s.2.contains t.2.1 && (t.1 != t.2.1)

def install (s : TallyState) (t : Ticket) (q : TallyRow) : TallyState :=
  (s.1,q::rest s t.1 t.2.1)

def trial (cap : Nat) (s : TallyState) (t : Ticket) : Option TallyState :=
  if legal s t then
    (Bundle.reduce cap (interface s t) [t.1,t.2.1]).bind fun q=>
      let out := install s t q
      if rank out.2<rank s.2 then some out else none
  else none

def choose (cap : Nat) (s : TallyState) : Option TallyState := (tickets s).findSome? (trial cap s)

theorem legal_exact (s : TallyState) (t : Ticket) : legal s t=true↔t.1∈s.2 ∧ t.2.1∈s.2 ∧ t.1≠t.2.1 := by
  simp [legal,and_assoc]

theorem rest_mem (s : TallyState) (r q z : TallyRow) : z∈rest s r q↔z∈s.2 ∧ z≠r ∧ z≠q := by
  simp [rest]

theorem local_valid (cap : Nat) (s : TallyState) (t : Ticket) (valid : ValidState cap s) (good : legal s t=true) :
    ∀ r∈[t.1,t.2.1],TallyProject.Valid cap r := by
  have fit := (legal_exact s t).mp good
  intro r rm
  rcases List.mem_cons.mp rm with same|tail
  · exact same ▸ valid t.1 fit.1
  · have same := List.mem_singleton.mp tail
    exact same ▸ valid t.2.1 fit.2.1

theorem reduce_valid (cap : Nat) (outside : List Nat) (rs : TallyRows) (q : TallyRow)
    (valid : ∀ r∈rs,TallyProject.Valid cap r) (hit : Bundle.reduce cap outside rs=some q) : TallyProject.Valid cap q := by
  cases h : Bundle.compile outside rs with
  | none => simp [Bundle.reduce,h] at hit
  | some d =>
    have eq : Bundle.project cap d=q := by simpa [Bundle.reduce,h] using hit
    have works := Bundle.compile_valid cap outside rs d valid h
    rw [←eq]
    exact ⟨works.2,works.1.1⟩

theorem trial_data (cap : Nat) (s : TallyState) (t : Ticket) (out : TallyState) (hit : trial cap s t=some out) :
    ∃ r : TallyRow,legal s t=true ∧ Bundle.reduce cap (interface s t) [t.1,t.2.1]=some r ∧
    install s t r=out ∧ rank out.2<rank s.2 := by
  by_cases legalHit : legal s t=true
  · cases localHit : Bundle.reduce cap (interface s t) [t.1,t.2.1] with
    | none => simp [trial,legalHit,localHit] at hit
    | some r =>
      by_cases small : rank (install s t r).2<rank s.2
      · have eq : install s t r=out := by simpa only [trial,ite_eq_left legalHit,localHit,Option.bind_some,ite_eq_left small,Option.some.injEq] using hit
        exact ⟨r,legalHit,rfl,eq,eq ▸ small⟩
      · simp [trial,legalHit,localHit,small] at hit
  · simp [trial,legalHit] at hit

theorem install_exact (cap : Nat) (s : TallyState) (t : Ticket) (q : TallyRow)
    (valid : ValidState cap s) (good : legal s t=true) (hit : Bundle.reduce cap (interface s t) [t.1,t.2.1]=some q) :
    (∃ a,Direction.Models (install s t q) a)↔∃ a,Direction.Models s a := by
  have localOk := local_valid cap s t valid good
  have legalData := (legal_exact s t).mp good
  constructor
  · rintro ⟨a,fit⟩
    have fitQ := fit.2 q List.mem_cons_self
    obtain ⟨b,same,works⟩ := (Bundle.reduce_exact cap (interface s t) [t.1,t.2.1] q localOk hit a).mpr fitQ
    refine ⟨b,⟨?_,?_⟩⟩
    · intro e em
      have old := fit.1 e em
      have eq : e.vars.map b=e.vars.map a := by
        apply List.map_congr_left
        intro x xm
        apply same
        exact List.mem_append_left _ (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,em,xm⟩))
      unfold AffineEquation.Holds at old ⊢
      rwa [eq]
    · intro r rm
      by_cases one : r=t.1
      · subst r
        exact works _ List.mem_cons_self
      · by_cases two : r=t.2.1
        · subst r
          exact works _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · have present := (rest_mem s t.1 t.2.1 r).mpr ⟨rm,one,two⟩
          have old := fit.2 r (List.mem_cons_of_mem _ present)
          have agree (p : Weight) (pm : p∈r.1) : b p.1=a p.1 :=
            same _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,present,List.mem_map_of_mem pm⟩)))
          unfold Direction.Holds at old ⊢
          rwa [TallyProject.read_agree b a r.1 agree]
  · rintro ⟨a,fit⟩
    refine ⟨a,⟨fit.1,?_⟩⟩
    intro r rm
    rcases List.mem_cons.mp rm with same|tail
    · subst r
      apply (Bundle.reduce_exact cap (interface s t) [t.1,t.2.1] q localOk hit a).mp
      refine ⟨a,fun _ _=>rfl,?_⟩
      intro z zm
      rcases List.mem_cons.mp zm with same|other
      · rw [same]
        exact fit.2 _ legalData.1
      · rw [List.mem_singleton.mp other]
        exact fit.2 _ legalData.2.1
    · exact fit.2 r ((rest_mem s t.1 t.2.1 r).mp tail).1

theorem trial_exact (cap : Nat) (s : TallyState) (t : Ticket) (out : TallyState) (valid : ValidState cap s)
    (hit : trial cap s t=some out) : (∃ a,Direction.Models out a)↔∃ a,Direction.Models s a := by
  obtain ⟨q,good,found,eq,_⟩ := trial_data cap s t out hit
  rw [←eq]
  exact install_exact cap s t q valid good found

theorem trial_valid (cap : Nat) (s : TallyState) (t : Ticket) (out : TallyState) (valid : ValidState cap s)
    (hit : trial cap s t=some out) : ValidState cap out := by
  obtain ⟨q,good,found,eq,_⟩ := trial_data cap s t out hit
  rw [←eq]
  intro r rm
  rcases List.mem_cons.mp rm with same|tail
  · subst r
    exact reduce_valid cap _ _ q (local_valid cap s t valid good) found
  · exact valid r ((rest_mem s t.1 t.2.1 r).mp tail).1

theorem choose_exact (cap : Nat) (s out : TallyState) (valid : ValidState cap s) (hit : choose cap s=some out) :
    (∃ a,Direction.Models out a)↔∃ a,Direction.Models s a := by
  obtain ⟨t,_,found⟩ := List.exists_of_findSome?_eq_some hit
  exact trial_exact cap s t out valid found

theorem choose_valid (cap : Nat) (s out : TallyState) (valid : ValidState cap s) (hit : choose cap s=some out) : ValidState cap out := by
  obtain ⟨t,_,found⟩ := List.exists_of_findSome?_eq_some hit
  exact trial_valid cap s t out valid found

theorem choose_decreases (cap : Nat) (s out : TallyState) (hit : choose cap s=some out) : rank out.2<rank s.2 := by
  obtain ⟨t,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨_,_,_,_,small⟩ := trial_data cap s t out found
  exact small

#print axioms trial_exact
#print axioms trial_valid
#print axioms choose_exact
#print axioms choose_valid
#print axioms choose_decreases

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Pair
