import ResidualAffineCoverAliasThreePin

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe

open Cslib Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem)
open LinearTwoPinMinimum (restrict_view without_support cofactor_linear support_length_of_residual)
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits (base base_binary base_subset)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree (NoTriangle)

set_option maxRecDepth 8500
set_option maxHeartbeats 1550000

def Own (f : CNF Nat) (r : Clause Nat) (v : Nat) : Prop :=
  ∀ s ∈ base f,s ≠ r → v ∉ support s

def PrivateEnds (f : CNF Nat) : Prop :=
  ∀ r ∈ base f,(support r).card = 2 ∧ ∃ v ∈ support r,Own f r v

/-- A private endpoint per binary row permits changing any one coordinate. -/
theorem private_toggle {f : CNF Nat} (privateEnds : PrivateEnds f) (x : Nat) :
    ∃ a b : Nat → Bool, (base f).eval a = true ∧ (base f).eval b = true ∧
      a x = false ∧ b x = true ∧ ∀ y,y ≠ x → a y = b y := by
  classical
  let Row := {r : Clause Nat // r ∈ base f}
  have leafExists (r : Row) : ∃ v ∈ support r.1,Own f r.1 v := (privateEnds r.1 r.2).2
  choose leaf leafOn owned using leafExists
  have partnerExists (r : Row) : ∃ w ∈ support r.1,w ≠ leaf r := by
    by_contra! missing
    have sub : support r.1 ⊆ {leaf r} := fun w hw => Finset.mem_singleton.mpr (missing w hw)
    have small := Finset.card_le_card sub
    rw [(privateEnds r.1 r.2).1,Finset.card_singleton] at small
    omega
  choose other otherOn apart using partnerExists
  let pick (r : Row) := if leaf r = x then other r else leaf r
  have pickOn (r : Row) : pick r ∈ support r.1 := by
    unfold pick
    split
    · exact otherOn r
    · exact leafOn r
  have pickAway (r : Row) : pick r ≠ x := by
    by_cases hit : leaf r = x
    · simpa [pick,hit] using (fun h : other r = x => apart r (h.trans hit.symm))
    · simp [pick,hit]
  have pickInjective : Function.Injective pick := by
    intro r s same
    apply Subtype.ext
    by_contra different
    by_cases left : leaf r = x
    · by_cases right : leaf s = x
      · exact owned r s.1 s.2 (Ne.symm different) (right.trans left.symm ▸ leafOn s)
      · have eq : leaf s = pick r := by simpa [pick,right] using same.symm
        exact owned s r.1 r.2 different (eq.symm ▸ pickOn r)
    · have eq : leaf r = pick s := by simpa [pick,left] using same
      exact owned r s.1 s.2 (Ne.symm different) (eq.symm ▸ pickOn s)
  have witnesses (r : Row) : ∃ l ∈ r.1,l.1 = pick r := support_mem.mp (pickOn r)
  choose lit inRow named using witnesses
  let build (b : Bool) (v : Nat) : Bool :=
    if v = x then b else if found : ∃ r : Row,pick r = v then (lit found.choose).2 else false
  have model (b : Bool) : (base f).eval (build b) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    let key : Row := ⟨r,hr⟩
    refine (Clause.eval_eq_true_iff ..).mpr ⟨lit key,inRow key,?_⟩
    have found : ∃ k : Row,pick k = pick key := ⟨key,rfl⟩
    have chosen : found.choose = key := pickInjective found.choose_spec
    simp [build,named key,pickAway key,found,chosen]
  exact ⟨build false,build true,model false,model true,by simp [build],by simp [build],
    fun v away => by simp [build,away]⟩

theorem private_frame_trial {f : CNF Nat} {pins : Clause Nat}
    (normal : Normalized (f.restrictList pins)) (privateEnds : PrivateEnds (f.restrictList pins)) :
    trial (f,pins) = false := by
  let g := f.restrictList pins
  have stable : Fixed g := by
    apply fixed_of_identity_views normal
    rintro ⟨v,b⟩ _
    unfold Backbone.view
    rw [lookup_of_toggle (private_toggle privateEnds v)]
    cases b <;> rfl
  have stopped : LinearFuel.close g = g := (LinearFuel.close_eq g).trans (close_of_fixed stable)
  obtain ⟨a,_,model,_⟩ := private_toggle privateEnds 0
  have stillLive : TwoSAT.solve (SourceTorso.binaryRows g) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨base_binary g,a,model⟩
  change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close g))) = false
  rw [stopped,stillLive]
  rfl

def pinNames (pins : Clause Nat) : Finset Nat := (pins.map Prod.fst).toFinset

def OffRow (f : CNF Nat) (pins : Clause Nat) : Prop :=
  ∀ r ∈ f,(support r ∩ pinNames pins).card ≤ 1

def CoOccurs (f : CNF Nat) (u v : Nat) : Prop := ∃ r ∈ f,u ∈ support r ∧ v ∈ support r

def PathThrough (f : CNF Nat) (p q w : Nat) : Prop :=
  ∃ r ∈ f,p ∈ support r ∧
    ∃ x ∈ support r, ∃ y ∈ support r,x ≠ y ∧ CoOccurs f q x ∧ CoOccurs f w y

theorem path_swap {f : CNF Nat} {p q w : Nat} (path : PathThrough f p q w) : PathThrough f p w q := by
  obtain ⟨r,hr,center,x,hx,y,hy,different,left,right⟩ := path
  exact ⟨r,hr,center,y,hy,x,hx,different.symm,right,left⟩

def Wedge (f : CNF Nat) (ns : Finset Nat) : Prop :=
  ∃ p ∈ ns, ∃ q ∈ ns, ∃ w ∈ ns,p ≠ q ∧ q ≠ w ∧ w ≠ p ∧ PathThrough f p q w

private structure Origin (f : CNF Nat) (ns : Finset Nat) (r : Clause Nat) where
  parent : Clause Nat
  present : parent ∈ f
  view : support r = support parent \ ns
  size : (support r).card = 2
  tag : Nat
  tagInput : tag ∈ ns
  tagParent : tag ∈ support parent

private theorem origin {f : CNF Nat} {pins : Clause Nat} (shape : HornPair.LinearThree f)
    (outside : OffRow f pins) {r : Clause Nat} (short : r ∈ base (f.restrictList pins)) :
    Nonempty (Origin f (pinNames pins) r) := by
  have present := base_subset (f.restrictList pins) short
  obtain ⟨s,hs,view⟩ := restrict_view present
  have supportEq : support r = support s \ pinNames pins := by rw [view,without_support,pinNames]
  have count := Finset.card_sdiff_add_card_inter (support s) (pinNames pins)
  rw [← supportEq,(shape.1 s hs).2] at count
  have upper : (support r).card ≤ 2 := (support_length_of_residual shape present).le.trans (base_binary _ r short)
  have lower := outside s hs
  have size : (support r).card = 2 := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (support s ∩ pinNames pins).card by omega)
  exact ⟨⟨s,hs,supportEq,size,x,(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hx).1⟩⟩

private theorem Origin.lift {f : CNF Nat} {ns : Finset Nat} {r : Clause Nat}
    (o : Origin f ns r) {x : Nat} (seen : x ∈ support r) : x ∈ support o.parent ∧ x ∉ ns := by
  rw [o.view] at seen
  exact Finset.mem_sdiff.mp seen

private theorem source_wedge {f : CNF Nat} {pins : Clause Nat} (shape : HornPair.LinearThree f)
    (triangle : NoTriangle f) (outside : OffRow f pins)
    {r s t : Clause Nat} (hr : r ∈ base (f.restrictList pins)) (hs : s ∈ base (f.restrictList pins))
    (ht : t ∈ base (f.restrictList pins)) (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r)
    {x y : Nat} (xr : x ∈ support r) (xs : x ∈ support s)
    (yr : y ∈ support r) (yt : y ∈ support t) (xy : x ≠ y) : Wedge f (pinNames pins) := by
  obtain ⟨p⟩ := origin shape outside hr
  obtain ⟨q⟩ := origin shape outside hs
  obtain ⟨v⟩ := origin shape outside ht
  have apart {r s : Clause Nat} (a : Origin f (pinNames pins) r) (b : Origin f (pinNames pins) s)
      (hr : r ∈ base (f.restrictList pins)) (hs : s ∈ base (f.restrictList pins))
      (diff : r ≠ s) : a.parent ≠ b.parent := by
    intro same
    have equal : support r = support s := by rw [a.view,b.view,same]
    have thin := cofactor_linear shape pins r (List.mem_toFinset.mpr (base_subset _ hr))
      s (List.mem_toFinset.mpr (base_subset _ hs)) diff
    rw [← equal,Finset.inter_self,a.size] at thin
    omega
  have pq := apart p q hr hs rs
  have qv := apart q v hs ht st
  have vp := apart v p ht hr tr
  have diffTag {r s : Clause Nat} (a : Origin f (pinNames pins) r) (b : Origin f (pinNames pins) s)
      (sep : a.parent ≠ b.parent) {u : Nat} (ur : u ∈ support r) (us : u ∈ support s) : a.tag ≠ b.tag := by
    intro same
    have two := Finset.one_lt_card.mpr
      ⟨a.tag,Finset.mem_inter.mpr ⟨a.tagParent,same.symm ▸ b.tagParent⟩,u,
        Finset.mem_inter.mpr ⟨(a.lift ur).1,(b.lift us).1⟩,
        fun eq => (a.lift ur).2 (eq ▸ a.tagInput)⟩
    exact (not_lt_of_ge (shape.2 _ a.present _ b.present sep)) two
  have tags : q.tag ≠ v.tag := by
    intro same
    rcases triangle _ p.present _ q.present _ v.present pq qv vp
      x (Finset.mem_inter.mpr ⟨(p.lift xr).1,(q.lift xs).1⟩)
      q.tag (Finset.mem_inter.mpr ⟨q.tagParent,same.symm ▸ v.tagParent⟩)
      y (Finset.mem_inter.mpr ⟨(v.lift yt).1,(p.lift yr).1⟩) with bad | bad | bad
    · exact (p.lift xr).2 (bad.symm ▸ q.tagInput)
    · exact (p.lift yr).2 (bad ▸ q.tagInput)
    · exact xy bad.symm
  exact ⟨p.tag,p.tagInput,q.tag,q.tagInput,v.tag,v.tagInput,diffTag p q pq xr xs,tags,
    diffTag v p vp yt yr,p.parent,p.present,p.tagParent,x,(p.lift xr).1,y,(p.lift yr).1,xy,
    ⟨q.parent,q.present,q.tagParent,(q.lift xs).1⟩,⟨v.parent,v.present,v.tagParent,(v.lift yt).1⟩⟩

private theorem private_of_no_wedge {f : CNF Nat} {pins : Clause Nat} (shape : HornPair.LinearThree f)
    (triangle : NoTriangle f) (outside : OffRow f pins) (quiet : ¬ Wedge f (pinNames pins)) :
    PrivateEnds (f.restrictList pins) := by
  classical
  let g := f.restrictList pins
  intro r hr
  obtain ⟨o⟩ := origin shape outside hr
  refine ⟨o.size,?_⟩
  by_contra absent
  have touched (x : Nat) (here : x ∈ support r) : ∃ s ∈ base g,s ≠ r ∧ x ∈ support s := by
    by_contra missed
    exact absent ⟨x,here,fun s hs apart present => missed ⟨s,hs,apart,present⟩⟩
  obtain ⟨x,xr,y,yr,xy⟩ := Finset.one_lt_card.mp (by rw [o.size]; decide)
  obtain ⟨s,hs,sr,xs⟩ := touched x xr
  obtain ⟨t,ht,tr,yt⟩ := touched y yr
  have st : s ≠ t := by
    intro eq
    subst t
    have thin := cofactor_linear shape pins r (List.mem_toFinset.mpr (base_subset _ hr))
      s (List.mem_toFinset.mpr (base_subset _ hs)) sr.symm
    exact xy (Finset.card_le_one.mp thin x (Finset.mem_inter.mpr ⟨xr,xs⟩)
      y (Finset.mem_inter.mpr ⟨yr,yt⟩))
  exact quiet (source_wedge shape triangle outside hr hs ht sr.symm st tr xr xs yr yt xy)

theorem trial_false_without_wedge {f : CNF Nat} {pins : Clause Nat} (shape : HornPair.LinearThree f)
    (triangle : NoTriangle f) (outside : OffRow f pins) (quiet : ¬ Wedge f (pinNames pins)) :
    trial (f,pins) = false :=
  private_frame_trial (normal_of_arity fun _ hr => (support_length_of_residual shape hr).symm)
    (private_of_no_wedge shape triangle outside quiet)

theorem successful_trial_has_wedge {f : CNF Nat} {pins : Clause Nat} (shape : HornPair.LinearThree f)
    (triangle : NoTriangle f) (outside : OffRow f pins) (hit : trial (f,pins) = true) :
    Wedge f (pinNames pins) := by
  by_contra quiet
  exact Bool.false_ne_true ((trial_false_without_wedge shape triangle outside quiet).symm.trans hit)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe
