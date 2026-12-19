import ResidualLinearPacketSyndromeWedgeAffineSource

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes

set_option maxHeartbeats 2000000

def blend (a b c : Potential) : Potential := fun v => a v + (b v + c v)

private theorem sum_blend (vs : List Nat) (a b c : Potential) :
    (vs.map (blend a b c)).sum = (vs.map a).sum + ((vs.map b).sum + (vs.map c).sum) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,ih,blend]
    ac_rfl

theorem affine_blend {sys : XORSAT.System} {a b c : Potential}
    (ha : sys.Holds a) (hb : sys.Holds b) (hc : sys.Holds c) : sys.Holds (blend a b c) := by
  intro eq he
  change (List.map (blend a b c) eq.vars).sum = eq.rhs
  have one := ha eq he
  have two := hb eq he
  have three := hc eq he
  change (List.map a eq.vars).sum = eq.rhs at one
  change (List.map b eq.vars).sum = eq.rhs at two
  change (List.map c eq.vars).sum = eq.rhs at three
  rw [sum_blend,one,two,three]
  cases eq.rhs <;> rfl

theorem edge_blend (a b c : Potential) (e : Edge) :
    edgeBit (blend a b c) e = (edgeBit a e ^^ (edgeBit b e ^^ edgeBit c e)) := by
  simp only [edgeBit,blend,← Bool.add_eq_xor]
  ac_rfl

private theorem triangle_bits (a : Potential) (w : Wedge) :
    edgeBit a (yz w) = (edgeBit a (xy w) ^^ edgeBit a (xz w)) := by
  unfold edgeBit xy xz yz
  cases a w.1 <;> cases a w.2.1 <;> cases a w.2.2 <;> rfl

private def Supported (sys : XORSAT.System) (w : Wedge) (b c : Bool) : Prop :=
  ∃ a : Potential, edgeBit a (xy w) = b ∧ edgeBit a (xz w) = c ∧ sys.Holds a

private theorem supported_blend {sys : XORSAT.System} {w : Wedge} {x y u v p q : Bool}
    (a : Supported sys w x y) (b : Supported sys w u v) (c : Supported sys w p q) :
    Supported sys w (x ^^ (u ^^ p)) (y ^^ (v ^^ q)) := by
  obtain ⟨a,ax,ay,ha⟩ := a
  obtain ⟨b,bx,by',hb⟩ := b
  obtain ⟨c,cx,cy,hc⟩ := c
  refine ⟨blend a b c,?_,?_,affine_blend ha hb hc⟩
  · rw [edge_blend,ax,bx,cx]
  · rw [edge_blend,ay,by',cy]

private theorem notForced {sys : XORSAT.System} {e : Edge}
    (test : ¬ SourceSeeds.tests sys e = true) : ∃ a : Potential, sys.Holds a ∧ edgeBit a e = true := by
  by_contra! denied
  apply test
  exact (SourceSeeds.tests_exact _ _).mpr (fun a base => Bool.eq_false_iff.mpr (denied a base))

theorem pending_full {sys : XORSAT.System} {w : Wedge}
    (pending : inspectOne (sys,w) = none) (b c : Bool) : trial sys w b c = true := by
  unfold inspectOne at pending
  split at pending
  · contradiction
  rename_i keepsZero
  split at pending
  · contradiction
  rename_i keepsXY
  split at pending
  · contradiction
  rename_i keepsXZ
  split at pending
  · contradiction
  rename_i keepsYZ
  have hZero : trial sys w false false = true := by
    change ¬ (!trial sys w false false) = true at keepsZero
    cases h : trial sys w false false <;> simp_all
  have pZero : Supported sys w false false := (trial_exact _ _ _ _).mp hZero
  have xActive : Supported sys w true false ∨ Supported sys w true true := by
    obtain ⟨p,base,first⟩ := notForced keepsXY
    cases which : edgeBit p (xz w) with
    | false => exact Or.inl ⟨p,first,which,base⟩
    | true => exact Or.inr ⟨p,first,which,base⟩
  have yActive : Supported sys w false true ∨ Supported sys w true true := by
    obtain ⟨p,base,second⟩ := notForced keepsXZ
    cases which : edgeBit p (xy w) with
    | false => exact Or.inl ⟨p,which,second,base⟩
    | true => exact Or.inr ⟨p,which,second,base⟩
  have diagonal : Supported sys w true false ∨ Supported sys w false true := by
    obtain ⟨p,base,both⟩ := notForced keepsYZ
    change edgeBit p (yz w) = true at both
    rw [triangle_bits] at both
    cases a : edgeBit p (xy w) <;> cases d : edgeBit p (xz w) <;> rw [a,d] at both
    · contradiction
    · exact Or.inr ⟨p,a,d,base⟩
    · exact Or.inl ⟨p,a,d,base⟩
    · contradiction
  have two :
      (Supported sys w true false ∧ Supported sys w false true) ∨
        (Supported sys w true false ∧ Supported sys w true true) ∨
        (Supported sys w false true ∧ Supported sys w true true) := by tauto
  obtain ⟨px,py,pz⟩ : Supported sys w true false ∧
      Supported sys w false true ∧ Supported sys w true true := by
    rcases two with ⟨x,y⟩ | ⟨x,z⟩ | ⟨y,z⟩
    · exact ⟨x,y,supported_blend pZero x y⟩
    · exact ⟨x,supported_blend pZero x z,z⟩
    · exact ⟨supported_blend pZero y z,y,z⟩
  apply (trial_exact _ _ _ _).mpr
  cases b <;> cases c
  · exact pZero
  · exact py
  · exact px
  · exact pz

theorem pending_no_affine_replacement {sys : XORSAT.System} {w : Wedge}
    (pending : inspectOne (sys,w) = none) :
    ¬ ∃ extra : XORSAT.System,
      ∀ a : Potential, sys.Holds a → (extra.Holds a ↔ wedgeHolds w a) := by
  rintro ⟨extra,exactly⟩
  obtain ⟨x,xx,xy',hx⟩ := (trial_exact _ _ _ _).mp (pending_full pending true false)
  obtain ⟨y,yx,yy,hy⟩ := (trial_exact _ _ _ _).mp (pending_full pending false true)
  obtain ⟨z,zx,zy,hz⟩ := (trial_exact _ _ _ _).mp (pending_full pending true true)
  have extraBlend := affine_blend ((exactly x hx).mpr (Or.inl xx))
    ((exactly y hy).mpr (Or.inr yy)) ((exactly z hz).mpr (Or.inl zx))
  have rejected := (exactly _ (affine_blend hx hy hz)).mp extraBlend
  change edgeBit (blend x y z) (xy w) = true ∨ edgeBit (blend x y z) (xz w) = true at rejected
  simp only [edge_blend,xx,xy',yx,yy,zx,zy] at rejected
  exact rejected.elim Bool.noConfusion Bool.noConfusion

theorem fixed_rows_full (s : State) {w : Wedge} (used : w ∈ (close s).2.2) (b c : Bool) :
    trial (active (close s)) w b c = true :=
  pending_full ((step_fixed_iff _).mp (close_fixed s) w used) b c

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource
