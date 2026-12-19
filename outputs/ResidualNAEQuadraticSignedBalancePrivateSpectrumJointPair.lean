import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointReachAlign

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow)
open Bundle (Axis)
set_option maxHeartbeats 1600000

abbrev Report := Axis×Vector×List Int
abbrev Data := Vector×Report×Report

def report (outside : List Nat) (r : TallyRow) : Report :=
  (Bundle.axis (TallyProject.publicPart outside r.1),TallyProject.hidden outside r.1,r.2)

def combineKey (r q : Report) : Vector := Bundle.chooseKey [r.1.1,q.1.1]

def compile (outside : List Nat) (r q : TallyRow) : Option Data :=
  let a := report outside r
  let b := report outside q
  let key := combineKey a b
  if Bundle.compatible key a.1 && Bundle.compatible key b.1 then some (key,a,b) else none

def accepts (r q : Report) (t : Int) (h : JointReach.Point) : Bool :=
  r.2.2.contains (r.1.2*t+h.1) && q.2.2.contains (q.1.2*t+h.2)

def Holds (d : Data) (a : Nat→Bool) : Prop := accepts d.2.1 d.2.2 (Gram.read a d.1)
  (Gram.read a d.2.1.2.1,Gram.read a d.2.2.2.1)=true

def Valid (cap : Nat) (outside : List Nat) (d : Data) : Prop :=
  TallyProject.mass d.1≤cap ∧ TallyProject.mass d.2.1.2.1≤cap ∧ TallyProject.mass d.2.2.2.1≤cap ∧
  (∀ p∈d.1,p.1∈outside) ∧ (∀ p∈d.2.1.2.1,p.1∉outside) ∧ (∀ p∈d.2.2.2.1,p.1∉outside)

theorem report_exact (outside : List Nat) (r : TallyRow) (key : Vector) (a : Nat→Bool)
    (fit : Bundle.compatible key (report outside r).1=true) :
    Direction.Holds a r↔(report outside r).2.2.contains
      ((report outside r).1.2*Gram.read a key+Gram.read a (report outside r).2.1)=true := by
  have eq := Bundle.axis_compatible (TallyProject.publicPart outside r.1) key a fit
  unfold Direction.Holds
  rw [TallyProject.split_read outside r.1,eq]
  exact List.contains_iff_mem.symm

theorem compile_exact (outside : List Nat) (r q : TallyRow) (d : Data) (hit : compile outside r q=some d) (a : Nat→Bool) :
    Holds d a↔Direction.Holds a r ∧ Direction.Holds a q := by
  let p := report outside r
  let t := report outside q
  let k := combineKey p t
  change (if Bundle.compatible k p.1 && Bundle.compatible k t.1 then some (k,p,t) else none)=some d at hit
  by_cases yes : (Bundle.compatible k p.1 && Bundle.compatible k t.1)=true
  · rw [ite_eq_left yes] at hit
    rw [←Option.some.inj hit]
    obtain ⟨a1,a2⟩ := Bool.and_eq_true_iff.mp yes
    exact (Bool.and_eq_true_iff).trans (and_congr (report_exact outside r k a a1).symm (report_exact outside q k a a2).symm)
  · rw [ite_eq_right yes] at hit
    contradiction

theorem public_valid (cap : Nat) (outside : List Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) :
    TallyProject.mass (report outside r).1.1≤cap ∧ (∀ p∈(report outside r).1.1,p.1∈outside) := by
  let part := TallyProject.publicPart outside r.1
  have sub : part.Sublist r.1 := List.filter_sublist
  refine ⟨(Bundle.axis_mass part).trans ((TallyProject.mass_sublist sub).trans valid.2),?_⟩
  intro p pm
  have live := Bundle.axis_scope part p pm
  obtain ⟨w,wm,eq⟩ := List.mem_map.mp live
  rw [←eq]
  exact List.contains_iff_mem.mp (List.mem_filter.mp wm).2

theorem hidden_valid (cap : Nat) (outside : List Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) :
    TallyProject.mass (report outside r).2.1≤cap ∧ (∀ p∈(report outside r).2.1,p.1∉outside) := by
  let part := TallyProject.hidden outside r.1
  have sub : part.Sublist r.1 := List.filter_sublist
  refine ⟨(TallyProject.mass_sublist sub).trans valid.2,?_⟩
  intro p pm
  have off := (List.mem_filter.mp pm).2
  simpa using off

theorem compile_valid (cap : Nat) (outside : List Nat) (r q : TallyRow) (d : Data)
    (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q) (hit : compile outside r q=some d) : Valid cap outside d := by
  let p := report outside r
  let t := report outside q
  let k := combineKey p t
  change (if Bundle.compatible k p.1 && Bundle.compatible k t.1 then some (k,p,t) else none)=some d at hit
  by_cases yes : (Bundle.compatible k p.1 && Bundle.compatible k t.1)=true
  · rw [ite_eq_left yes] at hit
    rw [←Option.some.inj hit]
    have a := hidden_valid cap outside r rv
    have b := hidden_valid cap outside q qv
    have keyBound : TallyProject.mass k≤cap ∧ (∀ p∈k,p.1∈outside) := by
      by_cases empty : k=[]
      · simp [empty,TallyProject.mass,Reach.magnitudes]
      · have live : k∈[p.1.1,t.1.1] := Bundle.choose_mem _ empty
        rcases List.mem_cons.mp live with eq|tail
        · rw [eq]; exact public_valid cap outside r rv
        · rw [List.mem_singleton.mp tail]; exact public_valid cap outside q qv
    exact ⟨keyBound.1,a.1,b.1,keyBound.2,a.2,b.2⟩
  · rw [ite_eq_right yes] at hit
    contradiction

def permits (r q : Report) (hs : List JointReach.Point) (t : Int) : Bool := hs.any (accepts r q t)

def project (cap : Nat) (d : Data) : TallyRow :=
  (d.1,(TallyProject.box cap).filter (permits d.2.1 d.2.2
    (JointReach.reach cap (JointReach.align d.2.1.2.1 d.2.2.2.1))))

theorem project_exact (cap : Nat) (outside : List Nat) (d : Data) (valid : Valid cap outside d) (a : Nat→Bool) :
    (∃ b : Nat→Bool,(∀ x∈outside,b x=a x) ∧ Holds d b)↔Direction.Holds a (project cap d) := by
  obtain ⟨bound,h1,h2,publicScope,hiddenOne,hiddenTwo⟩ := valid
  let p := d.1
  let r := d.2.1
  let q := d.2.2
  let hs := JointReach.reach cap (JointReach.align r.2.1 q.2.1)
  change _↔Gram.read a p∈(TallyProject.box cap).filter (permits r q hs)
  constructor
  · rintro ⟨b,same,fit⟩
    let z := (Gram.read b r.2.1,Gram.read b q.2.1)
    have live : z∈hs := (JointReach.aligned_reachable cap _ _ h1 h2 z).mpr ⟨b,rfl⟩
    have agree := TallyProject.read_agree b a p (fun w wm=>same _ (publicScope w wm))
    have works : accepts r q (Gram.read a p) z=true := by
      change accepts r q (Gram.read b p) z=true at fit
      rwa [agree] at fit
    exact List.mem_filter.mpr ⟨(TallyProject.box_exact cap _).mpr ((TallyProject.read_bound p a).trans
      (by exact_mod_cast bound)),List.any_eq_true.mpr ⟨z,live,works⟩⟩
  · intro hit
    obtain ⟨_,fits⟩ := List.mem_filter.mp hit
    obtain ⟨z,zm,ok⟩ := List.any_eq_true.mp fits
    obtain ⟨b,read⟩ := (JointReach.aligned_reachable cap _ _ h1 h2 z).mp zm
    let out (x : Nat) := if x∈outside then a x else b x
    have pubAgree (w : Weight) (wm : w∈p) : out w.1=a w.1 := by simp [out,publicScope w wm]
    have firstAgree (w : Weight) (wm : w∈r.2.1) : out w.1=b w.1 := by simp [out,hiddenOne w wm]
    have secondAgree (w : Weight) (wm : w∈q.2.1) : out w.1=b w.1 := by simp [out,hiddenTwo w wm]
    refine ⟨out,fun x xm=>by simp [out,xm],?_⟩
    change accepts r q (Gram.read out p) (Gram.read out r.2.1,Gram.read out q.2.1)=true
    rw [TallyProject.read_agree out a p pubAgree,TallyProject.read_agree out b r.2.1 firstAgree,
      TallyProject.read_agree out b q.2.1 secondAgree,read]
    exact ok

def reduce (cap : Nat) (outside : List Nat) (r q : TallyRow) : Option TallyRow := (compile outside r q).map (project cap)

theorem reduce_exact (cap : Nat) (outside : List Nat) (r q out : TallyRow)
    (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q) (hit : reduce cap outside r q=some out) (a : Nat→Bool) :
    (∃ b : Nat→Bool,(∀ x∈outside,b x=a x) ∧ Direction.Holds b r ∧ Direction.Holds b q)↔Direction.Holds a out := by
  cases h : compile outside r q with
  | none => simp [reduce,h] at hit
  | some d =>
    have eq : project cap d=out := by simpa [reduce,h] using hit
    rw [←eq,←project_exact cap outside d (compile_valid cap outside r q d rv qv h) a]
    exact exists_congr (fun b=>and_congr_right (fun _=>(compile_exact outside r q d h b).symm))

#print axioms compile_exact
#print axioms compile_valid
#print axioms project_exact
#print axioms reduce_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair
