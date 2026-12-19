import ResidualAffineSharedEliminationCNF
import ResidualComponentCutSignedQuotientNative

/-! One query batch certifies all pins and signed identifications used in a round. -/
namespace CanonicalResidual.ComponentCutAffineQuotient

open Cslib.Logic.PL Cslib.Complexity
open SemanticSupport
open ParityReach (Edge)
open ComponentCutLocalClosure (Stage)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

def signs (u v : Nat) : List Edge := [(u,v,false),(u,v,true)]

def candidates (f : CNF Nat) : List Edge :=
  let ns := f.distinctVars
  ns.flatMap fun u => (ns.filter fun v => decide (u ≤ v)).flatMap (signs u)

def equation (e : Edge) : AffineEquation Nat :=
  ⟨if e.1 = e.2.1 then [e.1] else [e.1,e.2.1],e.2.2⟩

def selected (p : List Edge × List Bool) : List Edge :=
  ((p.1.zip p.2).filter Prod.snd).map Prod.fst

def report (f : CNF Nat) : Bool × List Edge :=
  let jobs := candidates f
  let out := AffineSharedElimination.request (f,jobs.map equation)
  (out.1,selected (jobs,out.2))

def diagonal (e : Edge) : Bool := e.1 == e.2.1

def pins (es : List Edge) : Clause Nat := (es.filter diagonal).map Prod.snd

def links (es : List Edge) : List Edge := es.filter fun e => !diagonal e

theorem candidate_mem {f : CNF Nat} {u v : Nat} {b : Bool} :
    (u,v,b) ∈ candidates f ↔ u ∈ f.vars ∧ v ∈ f.vars ∧ u ≤ v := by
  constructor
  · intro h
    obtain ⟨x,hx,left⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,right⟩ := List.mem_flatMap.mp left
    obtain ⟨used,small⟩ := List.mem_filter.mp hy
    have shape : u = x ∧ v = y := by
      simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at right
      rcases right with h | h <;> cases h <;> simp
    exact ⟨CNF.mem_distinctVars.mp (shape.1.symm ▸ hx),CNF.mem_distinctVars.mp (shape.2.symm ▸ used),
      by simpa [shape.1,shape.2] using small⟩
  · rintro ⟨hu,hv,order⟩
    refine List.mem_flatMap.mpr ⟨u,CNF.mem_distinctVars.mpr hu,?_⟩
    refine List.mem_flatMap.mpr ⟨v,List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr hv,decide_eq_true order⟩,?_⟩
    cases b <;> simp [signs]

theorem selected_iff {es : List Edge} {bs : List Bool} {e : Edge} :
    e ∈ selected (es,bs) ↔ ∃ i : Nat, es[i]? = some e ∧ bs[i]? = some true := by
  constructor
  · intro h
    obtain ⟨⟨tag,bit⟩,used,rfl⟩ := List.mem_map.mp h
    obtain ⟨pair,truth⟩ := List.mem_filter.mp used
    have bitTrue : bit = true := truth
    subst bit
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp pair
    exact ⟨i,List.getElem?_zip_eq_some.mp atI⟩
  · rintro ⟨i,slot,truth⟩
    exact List.mem_map.mpr ⟨(e,true),List.mem_filter.mpr
      ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨slot,truth⟩),rfl⟩,rfl⟩

theorem report_iff (f : CNF Nat) (e : Edge) :
    e ∈ (report f).2 ↔ e ∈ candidates f ∧
      ∀ a, (AffineCertificate.extract f).Holds a → (equation e).Holds a := by
  let qs := (candidates f).map equation
  change e ∈ selected (candidates f,(AffineSharedElimination.run (AffineCertificate.extract f,qs)).2) ↔ _
  rw [selected_iff]
  constructor
  · rintro ⟨i,tag,passed⟩
    obtain ⟨q,seen,valid⟩ := (AffineSharedElimination.run_replies (AffineCertificate.extract f,qs) i).mp passed
    have atI : qs[i]? = some (equation e) := by simp [qs,List.getElem?_map,tag]
    rw [atI] at seen
    exact ⟨List.mem_of_getElem? tag,Option.some.inj seen ▸ valid⟩
  · rintro ⟨h,valid⟩
    obtain ⟨i,tag⟩ := List.mem_iff_getElem?.mp h
    apply Exists.intro i
    refine ⟨tag,(AffineSharedElimination.run_replies (AffineCertificate.extract f,qs) i).mpr ?_⟩
    exact ⟨equation e,by simp [qs,List.getElem?_map,tag],valid⟩

theorem report_refutes {f : CNF Nat} (dead : (report f).1 = false) : ¬ f.Satisfiable :=
  AffineSharedElimination.request_refutes dead

theorem report_live (f : CNF Nat) :
    (report f).1 = true ↔ XORSAT.Satisfiable (AffineCertificate.extract f) :=
  AffineSharedElimination.run_live _

private theorem report_equation {f : CNF Nat} {e : Edge} (used : e ∈ (report f).2) {a : Nat → Bool}
    (model : f.eval a = true) : (equation e).Holds a :=
  ((report_iff f e).mp used).2 a (AffineCertificate.extract_holds model)

theorem pins_sound {f : CNF Nat} {l : Literal Nat} (used : l ∈ pins (report f).2) {a : Nat → Bool}
    (model : f.eval a = true) : a l.1 = l.2 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  obtain ⟨listed,diag⟩ := List.mem_filter.mp he
  have same : e.1 = e.2.1 := beq_iff_eq.mp diag
  simpa [equation,AffineEquation.Holds,same] using report_equation listed model

theorem links_sound {f : CNF Nat} {e : Edge} (used : e ∈ links (report f).2) {a : Nat → Bool}
    (model : f.eval a = true) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  obtain ⟨listed,apart⟩ := List.mem_filter.mp used
  have ne : e.1 ≠ e.2.1 := by simpa [diagonal] using apart
  simpa [equation,AffineEquation.Holds,ne,Bool.add_eq_xor] using report_equation listed model

theorem pin_live {f : CNF Nat} {l : Literal Nat} (used : l ∈ pins (report f).2) : l.1 ∈ f.vars := by
  obtain ⟨⟨u,v,b⟩,entry,rfl⟩ := List.mem_map.mp used
  exact (candidate_mem.mp ((report_iff f _).mp (List.mem_filter.mp entry).1).1).2.1

theorem link_live {f : CNF Nat} {e : Edge} (used : e ∈ links (report f).2) :
    e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars ∧ e.1 ≠ e.2.1 := by
  rcases e with ⟨u,v,b⟩
  have listed := used
  obtain ⟨proof,apart⟩ := List.mem_filter.mp listed
  obtain ⟨left,right,_⟩ := candidate_mem.mp ((report_iff f _).mp proof).1
  exact ⟨left,right,by simpa [diagonal] using apart⟩

theorem split_length (es : List Edge) : (pins es).length + (links es).length = es.length := by
  simpa [pins,links,List.countP_eq_length_filter] using
    (List.length_eq_countP_add_countP diagonal (l := es)).symm

private theorem pinned_assignment (ls : Clause Nat) (a : Nat → Bool)
    (agrees : ∀ l ∈ ls, a l.1 = l.2) : CNF.applyAssignList ls a = a := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.applyAssignList_cons,ih (fun u hu => agrees u (List.mem_cons_of_mem _ hu)),
      ← agrees l List.mem_cons_self,Function.update_eq_self]

theorem restrict_forced {f : CNF Nat} (ps : Clause Nat)
    (forced : ∀ a, f.eval a = true → ∀ l ∈ ps, a l.1 = l.2) :
    (f.restrictList ps).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    rw [CNF.eval_restrictList] at yes
    exact ⟨_,yes⟩
  · rintro ⟨a,yes⟩
    refine ⟨a,?_⟩
    rwa [CNF.eval_restrictList,pinned_assignment ps a (forced a yes)]

theorem contract_sat (f : CNF Nat) :
    (BinaryQuotient.contract f (links (report f).2)).Satisfiable ↔ f.Satisfiable := by
  change CNF.Satisfiable (HornPair.clean (HornPair.quotientWith f (links (report f).2))).dedup ↔ _
  refine (PairComponents.Barrier.dedup_sat _).trans ?_
  refine (exists_congr (fun a => by rw [HornPair.clean_eval])).trans ?_
  exact HornPair.quotientWith_sat (fun a model _ used => links_sound used model)

end CanonicalResidual.ComponentCutAffineQuotient
