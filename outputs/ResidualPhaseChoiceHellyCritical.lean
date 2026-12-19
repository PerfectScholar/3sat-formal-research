import ResidualPhaseChoiceHellyAnchored

/-! A minimal failure of common support gives three private witnesses:
each witness supports all remaining choices except its own anchor. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical

open ChoicePair (Domain Choice Relation State Model Unique options)
open BinaryAffine (Lit)
open Anchored (Data Triple supports linked around)
open WideRelativeCompletion.PairCompatibility

abbrev Witnesses := Lit × Lit × Lit

def excludes (p : Relation × Domain) (a : Choice) (t : Witnesses) : Bool :=
  !supports p t.1 a && supports p t.2.1 a && supports p t.2.2 a

def privateWitnesses (p : Relation × Domain) (t : Triple) (z : Witnesses) : Bool :=
  excludes p t.1 z && excludes p t.2.1 (z.2.1,z.1,z.2.2) && excludes p t.2.2 (z.2.2,z.1,z.2.1)

def meets (p : Relation × Domain) (z : Witnesses) (a : Choice) : Bool :=
  supports p z.1 a && supports p z.2.1 a && supports p z.2.2 a

def fitsTriple (p : Relation × Domain) (w : Lit) (t : Triple) : Bool :=
  supports p w t.1 && supports p w t.2.1 && supports p w t.2.2

def keepTail (d : Data) (t : Triple) (z : Witnesses) (a : Choice) : Bool :=
  around d.2.1 t a && meets d.1 z a

def covers (d : Data) (t : Triple) (z : Witnesses) : Bool :=
  d.1.2.1.any fun w => fitsTriple d.1 w t && d.2.2.all fun a => !keepTail d t z a || supports d.1 w a

def checkWitnesses (d : Data) (t : Triple) (z : Witnesses) : Bool :=
  !privateWitnesses d.1 t z || covers d t z

def checkTriple (d : Data) (t : Triple) : Bool :=
  !linked d.2.1 t || d.1.2.1.all fun x => d.1.2.1.all fun y => d.1.2.1.all fun z => checkWitnesses d t (x,y,z)

def constraining (d : Data) (a : Choice) : Bool := d.1.2.1.any fun w => !(supports d.1 w a)

def anchors (d : Data) : List Choice := d.2.2.filter (constraining d)

def trim (d : Data) : Data := (d.1,(d.2.1,anchors d))

def checkActive (d : Data) : Bool :=
  d.2.2.all fun a => d.2.2.all fun b => d.2.2.all fun c => checkTriple d (a,b,c)

def check (d : Data) : Bool := checkActive (trim d)

def critical (s : State) (r : Domain) : Bool :=
  let out := project s r
  check ((s.2,r),(out.2,options out.1))

def eligible (s : State) (r : Domain) : Bool := Local.eligible s r || critical s r
def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)
def sweep (s : State) : State := advance^[s.1.length] s
def finish (s : State) : Option Bool := ChoicePair.decideResidual (sweep s)

set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

private theorem trueAt {d : Data} {t : Triple} {z : Witnesses} (hit : covers d t z = true) :
    ∃ w ∈ d.1.2.1, fitsTriple d.1 w t = true ∧ ∀ a ∈ d.2.2, keepTail d t z a = true → supports d.1 w a = true := by
  obtain ⟨w,hw,good⟩ := List.any_eq_true.mp hit
  have bits := Bool.and_eq_true_iff.mp good
  exact ⟨w,hw,bits.1,fun a ha h => by simpa [h] using List.all_eq_true.mp bits.2 a ha⟩

theorem coherent_symm (rel : Relation) (a b : Choice) : coherent rel a b = coherent rel b a := by
  by_cases same : a.1 = b.1
  · have ab : (a.1 == b.1) = true := beq_iff_eq.mpr same
    have ba : (b.1 == a.1) = true := beq_iff_eq.mpr same.symm
    simp only [coherent,ab,ba,ite_true]
    exact BEq.comm
  · simpa [coherent,same,Ne.symm same] using ChoicePair.allowed_symm rel a b

theorem check_trim (d : Data) : check (trim d) = check d := by
  have unchanged : trim (trim d) = trim d := by
    simp [trim,anchors,constraining,List.filter_filter]
    rfl
  exact congrArg checkActive unchanged

theorem check_of_anchored {d : Data} (old : Anchored.check d = true) : check d = true := by
  simp only [check,checkActive,List.all_eq_true]
  intro a ha b hb c hc
  by_cases pairLinks : linked d.2.1 (a,b,c) = true
  · have inPool (x : Choice) (hx : x ∈ anchors d) : x ∈ d.2.2 := (List.mem_filter.mp hx).1
    have oldTest := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp old a (inPool a ha)) b (inPool b hb)) c (inPool c hc)
    have scan : Helly.scan d.1.2.1 (d.2.2.filter (around d.2.1 (a,b,c))) (supports d.1) = true := by
      simpa [Anchored.checkTriple,pairLinks] using oldTest
    have linkBits : coherent d.2.1 a b = true ∧ coherent d.2.1 a c = true ∧ coherent d.2.1 b c = true := by
      simp only [linked,Anchored.distinctLink,Bool.and_eq_true,bne_iff_ne] at pairLinks
      obtain ⟨⟨⟨ab,abOk⟩,⟨ac,acOk⟩⟩,bc,bcOk⟩ := pairLinks
      exact ⟨by simpa [coherent,ab] using abOk,by simpa [coherent,ac] using acOk,by simpa [coherent,bc] using bcOk⟩
    have ba := (coherent_symm d.2.1 b a).trans linkBits.1
    have ca := (coherent_symm d.2.1 c a).trans linkBits.2.1
    have cb := (coherent_symm d.2.1 c b).trans linkBits.2.2
    have self (g : Choice) : coherent d.2.1 g g = true := by simp [coherent]
    have aroundA : around d.2.1 (a,b,c) a = true := by simp [around,ba,ca,self]
    have aroundB : around d.2.1 (a,b,c) b = true := by simp [around,linkBits.1,cb,self]
    have aroundC : around d.2.1 (a,b,c) c = true := by simp [around,linkBits.2,self]
    change checkTriple (trim d) (a,b,c) = true
    have projectedLinks : linked (trim d).2.1 (a,b,c) = true := pairLinks
    simp only [checkTriple,projectedLinks,Bool.not_true,Bool.false_or,List.all_eq_true]
    intro x hx y hy z hz
    by_cases masks : privateWitnesses d.1 (a,b,c) (x,y,z) = true
    · have hit2 (g : Choice) (h : meets d.1 (x,y,z) g = true) : Helly.twoOfSupport (supports d.1) x y z g = true := by
        rcases Bool.and_eq_true_iff.mp h with ⟨left,right⟩
        rcases Bool.and_eq_true_iff.mp left with ⟨one,two⟩
        simp [Helly.twoOfSupport,Helly.twoOf,one,two,right]
      have maskBits := Bool.and_eq_true_iff.mp masks
      have firstTwo := Bool.and_eq_true_iff.mp maskBits.1
      have a2 : Helly.twoOfSupport (supports d.1) x y z a = true := by
        have e := firstTwo.1
        simp only [excludes,Bool.and_eq_true] at e
        simp [Helly.twoOfSupport,Helly.twoOf,e.1.2,e.2]
      have b2 : Helly.twoOfSupport (supports d.1) x y z b = true := by
        have e := firstTwo.2
        simp only [excludes,Bool.and_eq_true] at e
        simp [Helly.twoOfSupport,Helly.twoOf,e.1.2,e.2]
      have c2 : Helly.twoOfSupport (supports d.1) x y z c = true := by
        have e := maskBits.2
        simp only [excludes,Bool.and_eq_true] at e
        simp [Helly.twoOfSupport,Helly.twoOf,e.1.2,e.2]
      obtain ⟨w,hw,good⟩ := (Helly.scan_exact ..).mp scan x hx y hy z hz
      have sa := good a (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inPool a ha,aroundA⟩,a2⟩)
      have sb := good b (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inPool b hb,aroundB⟩,b2⟩)
      have sc := good c (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inPool c hc,aroundC⟩,c2⟩)
      have tail : ∀ g ∈ (trim d).2.2, (!keepTail (trim d) (a,b,c) (x,y,z) g || supports d.1 w g) = true := by
        intro g hg
        cases h : keepTail (trim d) (a,b,c) (x,y,z) g with
        | false => simp
        | true =>
          have hit := Bool.and_eq_true_iff.mp h
          have ok := good g (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inPool g hg,hit.1⟩,hit2 g hit.2⟩)
          simp [ok]
      have covered : covers (trim d) (a,b,c) (x,y,z) = true :=
        List.any_eq_true.mpr ⟨w,hw,Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨sa,sb⟩,sc⟩,List.all_eq_true.mpr tail⟩⟩
      have privateSet : privateWitnesses (trim d).1 (a,b,c) (x,y,z) = true := masks
      simp [checkWitnesses,privateSet,covered]
    · have notPrivate : privateWitnesses (trim d).1 (a,b,c) (x,y,z) = false := Bool.eq_false_iff.mpr masks
      simp [checkWitnesses,notPrivate]
  · have notLinked : linked (trim d).2.1 (a,b,c) = false := Bool.eq_false_iff.mpr pairLinks
    simp [checkTriple,notLinked]

def TailLift (d : Data) (t : Triple) (z : Witnesses) : Prop :=
  ∀ q : List Choice, (∀ a ∈ q, a ∈ d.2.2 ∧ keepTail d t z a = true) →
    (∀ a ∈ q, ∀ b ∈ q, coherent d.2.1 a b = true) →
    ∃ w ∈ d.1.2.1, fitsTriple d.1 w t = true ∧ ∀ a ∈ q, supports d.1 w a = true

def ChecksTails (d : Data) : Prop :=
  ∀ a ∈ anchors d, ∀ b ∈ anchors d, ∀ c ∈ anchors d, linked d.2.1 (a,b,c) = true →
    ∀ x ∈ d.1.2.1, ∀ y ∈ d.1.2.1, ∀ z ∈ d.1.2.1,
      privateWitnesses d.1 (a,b,c) (x,y,z) = true → TailLift (trim d) (a,b,c) (x,y,z)

theorem tail_lift_of_covers {d : Data} {t : Triple} {z : Witnesses}
    (cover : covers d t z = true) : TailLift d t z := by
  intro q live _
  obtain ⟨w,hw,head,tail⟩ := trueAt cover
  exact ⟨w,hw,head,fun k hk => tail k (live k hk).1 (live k hk).2⟩

theorem checks_tails_of_check {d : Data} (passed : check d = true) : ChecksTails d := by
  intro a ha b hb c hc triangle x hx y hy z hz privateSet
  have tested := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp passed a ha) b hb) c hc
  have newTriangle : linked (trim d).2.1 (a,b,c) = true := triangle
  have all : (trim d).1.2.1.all (fun x => (trim d).1.2.1.all fun y => (trim d).1.2.1.all
      fun z => checkWitnesses (trim d) (a,b,c) (x,y,z)) = true := by
    simpa only [checkTriple,newTriangle,Bool.not_true,Bool.false_or] using tested
  have witnessCheck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all x hx) y hy) z hz
  have witnesses : privateWitnesses (trim d).1 (a,b,c) (x,y,z) = true := privateSet
  exact tail_lift_of_covers (by simpa [checkWitnesses,witnesses] using witnessCheck)

private theorem common_of_check {d : Data} (passed : ChecksTails d) (nonempty : d.1.2.1 ≠ [])
    (q : List Choice) (nodup : q.Nodup) (live : ∀ a ∈ q, a ∈ d.2.2)
    (fit : ∀ a ∈ q, ∀ b ∈ q, coherent d.2.1 a b = true)
    (pairs : Helly.PairwiseSupport d.1.2.1 (supports d.1) q) :
    Helly.Common d.1.2.1 (supports d.1) q := by
  classical
  have lift (fuel : Nat) (qs : List Choice) (bound : qs.length ≤ fuel) (nd : qs.Nodup)
      (sub : ∀ a ∈ qs, a ∈ d.2.2) (links : ∀ a ∈ qs, ∀ b ∈ qs, coherent d.2.1 a b = true)
      (pairwise : Helly.PairwiseSupport d.1.2.1 (supports d.1) qs) :
      Helly.Common d.1.2.1 (supports d.1) qs := by
    induction fuel generalizing qs with
    | zero =>
      have nil : qs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨w,hw,by simp [nil]⟩
    | succ fuel ih =>
      rcases qs with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
      · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
        exact ⟨w,hw,by simp⟩
      · obtain ⟨w,hw,good⟩ := pairwise a (by simp) a (by simp)
        exact ⟨w,hw,fun k hk => good k (List.mem_cons_of_mem _ hk)⟩
      · exact pairwise a (by simp) b (by simp)
      · by_contra fail
        let qs := a :: b :: c :: rest
        have aq : a ∈ qs := by simp [qs]
        have bq : b ∈ qs := by simp [qs]
        have cq : c ∈ qs := by simp [qs]
        have fromA : List.Sublist (b :: c :: rest) qs := List.Sublist.cons _ (List.Sublist.refl _)
        have fromB : List.Sublist (a :: c :: rest) qs := List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
        have fromC : List.Sublist (a :: b :: rest) qs := List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
        have smaller (q' : List Choice) (sm : q'.length ≤ fuel) (incl : List.Sublist q' qs) :
            Helly.Common d.1.2.1 (supports d.1) q' :=
          ih q' sm (incl.nodup nd) (fun _ h => sub _ (incl.subset h))
            (fun _ h _ k => links _ (incl.subset h) _ (incl.subset k))
            (fun _ h _ k => pairwise _ (incl.subset h) _ (incl.subset k))
        simp only [List.length_cons] at bound
        obtain ⟨x,hx,xc⟩ := smaller _ (by simp only [List.length_cons]; omega) fromA
        obtain ⟨y,hy,yc⟩ := smaller _ (by simp only [List.length_cons]; omega) fromB
        obtain ⟨z,hz,zc⟩ := smaller _ (by simp only [List.length_cons]; omega) fromC
        have xmiss : supports d.1 x a = false := Bool.eq_false_iff.mpr (fun ok =>
          fail ⟨x,hx,fun k hk => (List.mem_cons.mp hk).elim (fun h => h.symm ▸ ok) (xc k)⟩)
        have exceptB (k : Choice) (hk : k ∈ qs) : k = b ∨ k ∈ a :: c :: rest := by
          simp only [qs,List.mem_cons] at hk ⊢
          tauto
        have exceptC (k : Choice) (hk : k ∈ qs) : k = c ∨ k ∈ a :: b :: rest := by
          simp only [qs,List.mem_cons] at hk ⊢
          tauto
        have ymiss : supports d.1 y b = false := Bool.eq_false_iff.mpr (fun ok =>
          fail ⟨y,hy,fun k hk => (exceptB k hk).elim (fun h => h.symm ▸ ok) (yc k)⟩)
        have zmiss : supports d.1 z c = false := Bool.eq_false_iff.mpr (fun ok =>
          fail ⟨z,hz,fun k hk => (exceptC k hk).elim (fun h => h.symm ▸ ok) (zc k)⟩)
        have ab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have ac : a ≠ c := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have bc : b ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
        have triangle : linked d.2.1 (a,b,c) = true := by
          simp [linked,Anchored.link_of_coherent ab (links a aq b bq),Anchored.link_of_coherent ac (links a aq c cq),
            Anchored.link_of_coherent bc (links b bq c cq)]
        have privateSet : privateWitnesses d.1 (a,b,c) (x,y,z) = true := by
          simp [privateWitnesses,excludes,xmiss,ymiss,zmiss,xc b (by simp),xc c (by simp),
            yc a (by simp),yc c (by simp),zc a (by simp),zc b (by simp)]
        have candidate (a : Choice) (h : a ∈ qs) (w : Lit) (hw : w ∈ d.1.2.1)
            (bad : supports d.1 w a = false) : a ∈ anchors d :=
          List.mem_filter.mpr ⟨sub a h,List.any_eq_true.mpr ⟨w,hw,by simp [bad]⟩⟩
        let tail := rest.filter (constraining d)
        have inQ {k : Choice} (hk : k ∈ rest) : k ∈ qs := by simp [qs,hk]
        have present (k : Choice) (seen : k ∈ tail) : k ∈ (trim d).2.2 ∧ keepTail (trim d) (a,b,c) (x,y,z) k = true := by
          have ⟨hk,constrains⟩ := List.mem_filter.mp seen
          have belongs := inQ hk
          refine ⟨List.mem_filter.mpr ⟨sub k belongs,constrains⟩,?_⟩
          change keepTail d (a,b,c) (x,y,z) k = true
          simp [keepTail,around,meets,links a aq k belongs,links b bq k belongs,links c cq k belongs,
            xc k (by simp [hk]),yc k (by simp [hk]),zc k (by simp [hk])]
        have connected (k : Choice) (hk : k ∈ tail) (j : Choice) (hj : j ∈ tail) : coherent (trim d).2.1 k j = true :=
          links k (inQ (List.mem_filter.mp hk).1) j (inQ (List.mem_filter.mp hj).1)
        obtain ⟨w,hw,head,good⟩ := passed a (candidate a aq x hx xmiss) b (candidate b bq y hy ymiss)
          c (candidate c cq z hz zmiss) triangle x hx y hy z hz privateSet tail present connected
        have hb := Bool.and_eq_true_iff.mp head
        have abFit := Bool.and_eq_true_iff.mp hb.1
        apply fail
        refine ⟨w,hw,fun k hk => ?_⟩
        simp only [List.mem_cons] at hk
        rcases hk with rfl | rfl | rfl | hk
        · exact abFit.1
        · exact abFit.2
        · exact hb.2
        · by_cases yes : supports d.1 w k = true
          · exact yes
          · have bad := Bool.eq_false_iff.mpr yes
            exact good k (List.mem_filter.mpr ⟨hk,List.any_eq_true.mpr ⟨w,hw,by simp [bad]⟩⟩)
  exact lift q.length q le_rfl nodup live fit pairs

theorem critical_common_of_tails {s : State} {r : Domain} (nonempty : r.1 ≠ [])
    (pass : ChecksTails ((s.2,r),((project s r).2,options (project s r).1)))
    (q : List Choice) (live : ∀ a ∈ q, a ∈ options (project s r).1)
    (fit : ∀ a ∈ q, ∀ b ∈ q, coherent (project s r).2 a b = true) :
    Helly.Common r.1 (supports (s.2,r)) q := by
  have sub (a : Choice) (h : a ∈ q.dedup) : a ∈ q := List.mem_dedup.mp h
  obtain ⟨z,hz,good⟩ := common_of_check pass nonempty q.dedup (List.nodup_dedup _)
    (fun a ha => live a (sub a ha)) (fun a ha b hb => fit a (sub a ha) b (sub b hb))
    (fun a ha b hb => Anchored.support_pair (live a (sub a ha)) (fit a (sub a ha) b (sub b hb)))
  exact ⟨z,hz,fun a ha => good a (List.mem_dedup.mpr ha)⟩

theorem critical_common {s : State} {r : Domain} (nonempty : r.1 ≠ []) (pass : critical s r = true)
    (q : List Choice) (live : ∀ a ∈ q, a ∈ options (project s r).1)
    (fit : ∀ a ∈ q, ∀ b ∈ q, coherent (project s r).2 a b = true) :
    Helly.Common r.1 (supports (s.2,r)) q :=
  critical_common_of_tails nonempty (checks_tails_of_check pass) q live fit

theorem critical_project_exact {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (nonempty : r.1 ≠ []) (pass : critical s r = true) : Model (project s r) ↔ Model s :=
  project_exact_of_common unique used (critical_common nonempty pass)

theorem advance_exact {s : State} (unique : Unique s) : Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa [advance,empty] using unique
  cases selected : pick s with
  | none => simpa [advance,empty,selected] using unique
  | some r =>
    have seen := List.mem_of_find?_eq_some selected
    have nonempty : r.1 ≠ [] := fun eq => empty (List.any_eq_true.mpr ⟨r,seen,by simp [eq]⟩)
    rw [advance,ite_eq_right empty,selected]
    refine ⟨project_unique unique,?_⟩
    rcases Bool.or_eq_true_iff.mp (List.find?_some selected : eligible s r = true) with old | refined
    · exact project_exact unique seen nonempty ((Local.eligible_eq s r) ▸ old)
    · exact critical_project_exact unique seen nonempty refined

theorem sweep_exact {s : State} (unique : Unique s) : Unique (sweep s) ∧ (Model (sweep s) ↔ Model s) := by
  have invariant (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact invariant _

theorem finish_exact {s : State} (unique : Unique s) {b : Bool} (out : finish s = some b) :
    b = true ↔ ¬ Model s :=
  (ChoicePair.residual_exact out).trans (not_congr (sweep_exact unique).2)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical
