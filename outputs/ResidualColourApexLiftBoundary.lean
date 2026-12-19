import ResidualColourApexLift

namespace CanonicalResidual.ColourApexFold.ApexLift

open Cslib.Logic.PL

def TriangleFree (g : Graph) : Prop :=
  ∀ a ∈ g.1,∀ b ∈ g.1,∀ c ∈ g.1,
    adjacent g a b = true → adjacent g b c = true → adjacent g c a = true → False

def HasPentagon (g : Graph) : Prop :=
  ∃ a ∈ g.1,∃ b ∈ g.1,∃ c ∈ g.1,∃ d ∈ g.1,∃ e ∈ g.1,
    ([a,b,c,d,e] : List Nat).Nodup ∧ adjacent g a b = true ∧ adjacent g b c = true ∧
      adjacent g c d = true ∧ adjacent g d e = true ∧ adjacent g e a = true

theorem lift_edge_forces_pentagon {g : Graph} {apex : Nat} {e : Edge}
    (inGraph : apex ∈ g.1) (noTriangle : TriangleFree g) (edge : e ∈ (lift g apex).2) : HasPentagon g := by
  obtain ⟨u,v,t,s,original,⟨hu,hv,ht,hs,cross,other⟩,_⟩ := lift_edge_data edge
  have ⟨tOld,apexT⟩ := mem_shadows.mp ht
  have ⟨sOld,apexS⟩ := mem_shadows.mp hs
  have line : adjacent g u v = true := adjacent_iff.mpr (.inl original)
  have reverse {x y : Nat} (link : adjacent g x y = true) : adjacent g y x = true :=
    (adjacent_symm g x y) ▸ link
  have loopless (x : Nat) (used : x ∈ g.1) : adjacent g x x = false := by
    apply Bool.eq_false_iff.mpr
    intro same
    exact noTriangle x used x used x used same same same
  have notU : adjacent g apex u = false := Bool.eq_false_iff.mpr
    (fun yes => noTriangle apex inGraph s sOld u hu apexS other (reverse yes))
  have notV : adjacent g apex v = false := Bool.eq_false_iff.mpr
    (fun yes => noTriangle apex inGraph t tOld v hv apexT cross (reverse yes))
  have aT : apex ≠ t := by
    intro eq
    subst t
    exact Bool.false_ne_true ((loopless apex inGraph).symm.trans apexT)
  have aS : apex ≠ s := by
    intro eq
    subst s
    exact Bool.false_ne_true ((loopless apex inGraph).symm.trans apexS)
  have aU : apex ≠ u := by
    intro eq
    subst u
    exact Bool.false_ne_true (notV.symm.trans line)
  have aV : apex ≠ v := by
    intro eq
    subst v
    exact Bool.false_ne_true (notU.symm.trans (reverse line))
  have tU : t ≠ u := by
    intro eq
    subst t
    exact Bool.false_ne_true (notU.symm.trans apexT)
  have tV : t ≠ v := by
    intro eq
    subst t
    exact Bool.false_ne_true (notV.symm.trans apexT)
  have sU : s ≠ u := by
    intro eq
    subst s
    exact Bool.false_ne_true (notU.symm.trans apexS)
  have sV : s ≠ v := by
    intro eq
    subst s
    exact Bool.false_ne_true (notV.symm.trans apexS)
  have tS : t ≠ s := by
    intro eq
    subst s
    exact noTriangle u hu v hv t tOld line (reverse cross) other
  have vU : v ≠ u := by
    intro eq
    subst v
    exact Bool.false_ne_true ((loopless u hu).symm.trans line)
  have distinct : ([apex,t,v,u,s] : List Nat).Nodup := by
    simp [aT,aS,aU,aV,tU,tV,sU.symm,sV.symm,tS,vU]
  exact ⟨apex,inGraph,t,tOld,v,hv,u,hu,s,sOld,distinct,apexT,cross,reverse line,reverse other,reverse apexS⟩

theorem lift_edgeless_of_no_pentagon {g : Graph} {apex : Nat} (inGraph : apex ∈ g.1)
    (noTriangle : TriangleFree g) (noFive : ¬ HasPentagon g) : (lift g apex).2 = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun _ e => noFive (lift_edge_forces_pentagon inGraph noTriangle e))

theorem rejects_false_of_no_short_odd_cycles {g : Graph} (noTriangle : TriangleFree g)
    (noFive : ¬ HasPentagon g) : rejects g = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨a,located,found⟩ := List.any_eq_true.mp hit
  have empty := lift_edgeless_of_no_pentagon located noTriangle noFive
  have feasible : Colourable (lift g a) 2 := by
    refine ⟨fun _ => 0,?_⟩
    intro u hu v hv linked
    simp [adjacent,empty] at linked
  exact rejects_at_iff.mp found feasible

end CanonicalResidual.ColourApexFold.ApexLift
