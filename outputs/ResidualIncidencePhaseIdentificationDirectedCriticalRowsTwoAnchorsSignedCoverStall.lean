import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallFrame

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall

open Cslib.Logic.PL Cslib.Complexity Finset DistinctSupports
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.LinearTwoPinMinimum (withoutNames)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Shape)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope
  (assume assume_width pins_exact)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots)

namespace Probe
export CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure
  (prepared retained trim trim_sound retained_width)
end Probe

set_option maxRecDepth 19500
set_option maxHeartbeats 3000000

private theorem empty_binary {f : Rows} (shape : HornPair.LinearThree f) : binaryRows f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  simp [(shape.1 r hr).1]

private theorem away_eval {c : Clause'} {a : Nat → Bool} {l : Literal Nat} (away : l.1 ∉ support c) :
    c.eval (Function.update a l.1 l.2) = c.eval a := by
  apply Bool.eq_iff_iff.mpr
  have stable (p : Literal Nat) (used : p ∈ c) :
      Function.update a l.1 l.2 p.1 = a p.1 := Function.update_of_ne
    (fun same => away (support_mem.mpr ⟨p,used,same⟩)) _ _
  simp only [Clause.eval_eq_true_iff]
  exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp,(stable p hp).symm.trans h⟩,
    fun ⟨p,hp,h⟩ => ⟨p,hp,(stable p hp).trans h⟩⟩

theorem packet_of_touching {f : Rows} (shape : HornPair.LinearThree f) {c : Clause'} {a : Nat → Bool}
    (off : c.eval a = false) (localModel : ∀ r ∈ f,¬Disjoint (support r) (support c) → r.eval a = true) :
    (packet f c).eval a = true := by
  have base (b : Nat → Bool) (pins : c.eval b = false) : (assume (binaryRows f) c).eval b = true := by
    simp [assume,empty_binary shape,AffineCertificate.assumptions_false pins]
  rw [packet,ProbeRows.prepared,CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨base a off,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  have short := Probe.retained_width _ f _ hr
  by_cases touch : Disjoint (support q) (support c)
  · have noTrimming : Probe.trim (OracleTable.build (assume (binaryRows f) c)) q = q := by
      unfold Probe.trim
      have all : ∀ l ∈ q,ProjectedPins.Shared.check (OracleTable.build (assume (binaryRows f) c)) [l] = true := by
        intro l hl
        have away : l.1 ∉ support c :=
          Finset.disjoint_left.mp touch (support_mem.mpr ⟨l,hl,rfl⟩)
        apply (pins_exact (assume_width (binary_frame_width f) c) [l]).mpr
        refine ⟨Function.update a l.1 l.2,base _ ((away_eval away).trans off),?_⟩
        intro p used
        obtain rfl := List.mem_singleton.mp used
        exact Function.update_self _ _ _
      rw [List.filter_eq_self.mpr all,List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (row_distinct shape hq))]
    rw [noTrimming,(shape.1 q hq).1] at short
    omega
  · rw [Probe.trim_sound (assume_width (binary_frame_width f) c) _ (base a off)]
    exact localModel q hq touch

def fill (center : Clause') (y : Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  match center.find? fun l => l.1 == v with
  | none => a v
  | some l => if v = y then l.2 else !l.2

theorem fill_off {center : Clause'} {y v : Nat} {a : Nat → Bool} (away : v ∉ support center) :
    fill center y a v = a v := by
  unfold fill
  have no : center.find? (fun l => l.1 == v) = none := List.find?_eq_none.mpr
    (fun l used hit => away (support_mem.mpr ⟨l,used,beq_iff_eq.mp hit⟩))
  rw [no]

theorem fill_on {center : Clause'} {y : Nat} {a : Nat → Bool} {l : Literal Nat}
    (nd : (center.map Prod.fst).Nodup) (used : l ∈ center) :
    fill center y a l.1 = if l.1 = y then l.2 else !l.2 := by
  unfold fill
  cases h : center.find? (fun p => p.1 == l.1) with
  | none =>
    have no := List.find?_eq_none.mp h l used
    simp at no
  | some p =>
    have same := List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some h) used
      (beq_iff_eq.mp (List.find?_some (p := fun p : Literal Nat => p.1 == l.1) h))
    rw [same]

theorem central_packet_model {f : Rows} (shape : HornPair.LinearThree f)
    {center : Clause'} (hc : center ∈ f) {y : Nat} {sign : Bool} (localLit : (y,sign) ∈ center)
    {a : Nat → Bool} (frameModel : (frame f center).eval a = true) :
    (packet f (tail center y)).eval (fill center y a) = true := by
  have distinct := row_distinct shape hc
  have off (l : Literal Nat) (hl : l ∈ tail center y) :
      fill center y a l.1 = !l.2 := by
    obtain ⟨used,away⟩ := tail_mem.mp hl
    simp only [fill_on distinct used,away,ite_false]
  apply packet_of_touching shape
  · apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    rw [off l hl] at bit
    obtain ⟨_,b⟩ := l
    cases b <;> contradiction
  · intro r hr touch
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases same : r = center
    · subst r
      exact ⟨(y,sign),localLit,by simpa using
        (fill_on (y := y) (a := a) distinct localLit)⟩
    · have used : withoutNames r (support center) ∈ frame f center :=
        frame_mem.mpr ⟨r,hr,same,
          fun h => touch (Finset.disjoint_left.mpr fun x xr xt =>
            Finset.disjoint_left.mp h xr (support_mem.mpr
              (by obtain ⟨l,hl,eq⟩ := support_mem.mp xt
                  exact ⟨l,(tail_mem.mp hl).1,eq⟩)) ),rfl⟩
      obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp frameModel _ used)
      obtain ⟨h,away⟩ := List.mem_filter.mp hl
      exact ⟨l,h,(fill_off (of_decide_eq_true away)).trans bit⟩

theorem opposite_rows_conflict {f : Rows} (shape : Shape f) {x z y : Nat} (apart : x ≠ z)
    {pos neg : Clause'} (hp : pos ∈ f) (hn : neg ∈ f) (atP : (y,true) ∈ pos) (atN : (y,false) ∈ neg)
    (px : x ∉ support pos) (pz : z ∉ support pos) (nx : x ∉ support neg) (nz : z ∉ support neg)
    (w : Word) : fits (masks (reports f) (y,x,z)) w = false := by
  obtain ⟨u,v,⟨a,ma,ca⟩,⟨b,mb,cb⟩⟩ := common_phase (frame_shape shape hp) (frame_shape shape hn) apart
  have pJob : ((y,true),tail pos y) ∈ jobs f := jobs_mem.mpr
    ⟨pos,hp,atP,fun opposed => Bool.false_ne_true
      (literal_sign_unique (row_distinct shape.1 hp) opposed atP),rfl⟩
  have nJob : ((y,false),tail neg y) ∈ jobs f := jobs_mem.mpr
    ⟨neg,hn,atN,fun opposed => Bool.false_ne_true
      (literal_sign_unique (row_distinct shape.1 hn) atN opposed),rfl⟩
  have wantTrue : needs (reports f) (y,x,z) true u v = true := (needs_exact ..).mpr
    ⟨_,pJob,rfl,fill pos y a,central_packet_model shape.1 hp atP ma,
      (fill_off px).trans (ca (x,u) (by simp)),(fill_off pz).trans (ca (z,v) (by simp))⟩
  have wantFalse : needs (reports f) (y,x,z) false u v = true := (needs_exact ..).mpr
    ⟨_,nJob,rfl,fill neg y b,central_packet_model shape.1 hn atN mb,
      (fill_off nx).trans (cb (x,u) (by simp)),(fill_off nz).trans (cb (z,v) (by simp))⟩
  apply Bool.eq_false_of_not_eq_true
  intro okay
  have agreed := (fits_exact ..).mp okay
  exact Bool.false_ne_true ((agreed false u v wantFalse).symm.trans (agreed true u v wantTrue))

def ThreeRows (f : Rows) (v : Nat) (sign : Bool) : Prop :=
  ∃ a ∈ f,∃ b ∈ f,∃ c ∈ f,a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (v,sign) ∈ a ∧ (v,sign) ∈ b ∧ (v,sign) ∈ c

def Balanced (f : Rows) : Prop := ∀ v ∈ f.vars,∀ sign,ThreeRows f v sign

theorem three_rows_find {f : Rows} (shape : HornPair.LinearThree f)
    {y x z : Nat} (hx : x ≠ y) (hz : z ≠ y) {s : Bool} (rich : ThreeRows f y s) :
    ∃ r ∈ f,(y,s) ∈ r ∧ x ∉ support r ∧ z ∉ support r := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,ya,yb,yc⟩ := rich
  have shared (r q : Clause') (hr : r ∈ f) (hq : q ∈ f) (ne : r ≠ q)
      (p : (y,s) ∈ r) (t : (y,s) ∈ q) {v : Nat} (other : v ≠ y) (used : v ∈ support r) :
      v ∉ support q := fun h => other (two_intersect (shape.2 r hr q hq ne)
        used h (support_mem.mpr ⟨_,p,rfl⟩) (support_mem.mpr ⟨_,t,rfl⟩))
  by_cases first : x ∈ support a
  · have xb := shared a b ha hb ab ya yb hx first
    by_cases second : z ∈ support b
    · exact ⟨c,hc,yc,shared a c ha hc ac ya yc hx first,shared b c hb hc bc yb yc hz second⟩
    · exact ⟨b,hb,yb,xb,second⟩
  · by_cases second : z ∈ support a
    · have zb := shared a b ha hb ab ya yb hz second
      by_cases third : x ∈ support b
      · exact ⟨c,hc,yc,shared b c hb hc bc yb yc hx third,shared a c ha hc ac ya yc hz second⟩
      · exact ⟨b,hb,yb,third,zb⟩
    · exact ⟨a,ha,ya,first,second⟩

theorem no_word {f : Rows} (shape : Shape f) (balanced : Balanced f) {y x z : Nat}
    (live : y ∈ f.vars) (hx : x ≠ y) (hz : z ≠ y) (xz : x ≠ z) (w : Word) :
    fits (masks (reports f) (y,x,z)) w = false := by
  obtain ⟨p,hp,hpt,px,pz⟩ := three_rows_find shape.1 hx hz (balanced y live true)
  obtain ⟨n,hn,hnt,nx,nz⟩ := three_rows_find shape.1 hx hz (balanced y live false)
  exact opposite_rows_conflict shape xz hp hn hpt hnt px pz nx nz w

theorem options_empty {f : Rows} (shape : Shape f) (balanced : Balanced f) {y : Nat}
    (live : y ∈ f.vars) (p : Anchors) : options (reports f) p y = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s hs
  obtain ⟨admit,_,fit⟩ := options_sound hs
  obtain ⟨⟨hx,hz⟩,xz⟩ : (p.1 ≠ y ∧ p.2 ≠ y) ∧ p.1 ≠ p.2 := by
    simpa only [admissible,Bool.and_eq_true_iff,bne_iff_ne] using admit
  have impossible := no_word shape balanced live hx hz xz (orient s.1 s.2)
  rw [fit] at impossible
  exact Bool.false_ne_true impossible.symm

theorem discover_stalls {f : Rows} (shape : Shape f) (balanced : Balanced f) :
    SignedCover.discover f = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro p _
  have empty : cards (reports f) (pivots f) p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    rw [options_empty shape balanced (List.mem_dedup.mp hv)]
    exact Bool.false_ne_true
  simp [plan,empty]

#print axioms packet_of_touching
#print axioms central_packet_model
#print axioms opposite_rows_conflict
#print axioms three_rows_find
#print axioms no_word
#print axioms discover_stalls

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall
