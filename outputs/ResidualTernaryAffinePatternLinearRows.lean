import ResidualTernaryAffinePatternInvariance
import ResidualTernaryPairFeedbackBarrier

/-! Three pinned values can survive every pair of rows in a linear ternary family. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.Invariance

open Cslib.Logic.PL Cslib.Complexity Finset
open Feedback.Pairwise (namesOf Genuine LinearMeet)
open ProjectionWidth.Unate (flip eval_flip)

structure LinearRows (f : Form) : Prop where
  genuine : ∀ r ∈ f, Genuine r
  pairs : ∀ r ∈ f, ∀ s ∈ f, r = s ∨ s = r.map flip ∨ LinearMeet r s

def Inside (ns : Names) (r : Clause Nat) : Prop := namesOf r ⊆ ns

def Respects (f : Form) (ns : Names) (a : Assignment) : Prop :=
  ∀ r ∈ f, Inside ns r → r.eval a = true

private theorem keeps_eval {ns : Names} {r : Clause Nat} (whole : Inside ns r)
    {a b : Assignment} (agrees : SameOn ns a b) : r.eval a = r.eval b :=
  Clause.eval_congr (fun _ hl => agrees _ (whole (List.mem_map_of_mem hl)))

private theorem free_literal {ns : Names} {r : Clause Nat} (free : ¬ Inside ns r) :
    ∃ l ∈ r, l.1 ∉ ns := by
  by_contra no
  apply free
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  by_contra off
  exact no ⟨l,hl,off⟩

private theorem meets_once {r s : Clause Nat} (meet : LinearMeet r s)
    {x y : Nat} (hrx : x ∈ namesOf r) (hsx : x ∈ namesOf s)
    (hry : y ∈ namesOf r) (hsy : y ∈ namesOf s) : x = y := by
  by_contra apart
  let used := (namesOf r).filter ((namesOf s).contains ·)
  have sub : [x,y] ⊆ used := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact List.mem_filter.mpr ⟨hrx,List.contains_iff_mem.mpr hsx⟩
    · exact List.mem_filter.mpr ⟨hry,List.contains_iff_mem.mpr hsy⟩
  have size := (show ([x,y] : Names).Nodup from by simp [apart]).length_le_of_subset sub
  change used.length ≤ 1 at meet
  change 2 ≤ used.length at size
  omega

private theorem separate_free {ns : Names} (small : ns.length ≤ 3) {r s : Clause Nat}
    (first : Genuine r) (second : Genuine s) (meet : LinearMeet r s)
    (freeR : ¬ Inside ns r) (freeS : ¬ Inside ns s) :
    ∃ l ∈ r, ∃ m ∈ s, l.1 ∉ ns ∧ m.1 ∉ ns ∧ l.1 ≠ m.1 := by
  classical
  obtain ⟨l,hl,lFree⟩ := free_literal freeR
  obtain ⟨m,hm,mFree⟩ := free_literal freeS
  by_contra failure
  have same : l.1 = m.1 := Classical.byContradiction fun h => failure ⟨l,hl,m,hm,lFree,mFree,h⟩
  let a := (namesOf r).toFinset.erase l.1
  let b := (namesOf s).toFinset.erase l.1
  have lr : l.1 ∈ namesOf r := List.mem_map_of_mem hl
  have ls : l.1 ∈ namesOf s := same.symm ▸ List.mem_map_of_mem hm
  have sizes : a.card = 2 ∧ b.card = 2 := by
    simp [a,b,Finset.card_erase_of_mem,List.mem_toFinset.mpr lr,List.mem_toFinset.mpr ls,
      List.toFinset_card_of_nodup first.2,List.toFinset_card_of_nodup second.2,namesOf,first.1,second.1]
  have apart : Disjoint a b := Finset.disjoint_left.mpr fun z za zb => by
    obtain ⟨za',fromR⟩ := Finset.mem_erase.mp za
    have fromS := (Finset.mem_erase.mp zb).2
    exact za' (meets_once meet lr ls (List.mem_toFinset.mp fromR) (List.mem_toFinset.mp fromS)).symm
  have included : a ∪ b ⊆ ns.toFinset := by
    intro v hv
    apply List.mem_toFinset.mpr
    by_contra free
    rcases Finset.mem_union.mp hv with left | right
    · have mark : v ∈ (namesOf r).toFinset.erase l.1 := left
      obtain ⟨away,fromR⟩ := Finset.mem_erase.mp mark
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp fromR)
      exact failure ⟨q,hq,m,hm,free,mFree,fun eq => away (eq.trans same.symm)⟩
    · have mark : v ∈ (namesOf s).toFinset.erase l.1 := right
      obtain ⟨away,fromS⟩ := Finset.mem_erase.mp mark
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp fromS)
      exact failure ⟨l,hl,q,hq,lFree,free,Ne.symm away⟩
  have high := Finset.card_le_card included
  rw [Finset.card_union_of_disjoint apart,sizes.1,sizes.2] at high
  have upper := List.toFinset_card_le ns
  omega

private theorem one_patch {ns : Names} {a : Assignment} {r : Clause Nat}
    (ready : Inside ns r → r.eval a = true) :
    ∃ t, SameOn ns t a ∧ r.eval t = true := by
  by_cases inside : Inside ns r
  · exact ⟨a,fun _ _ => rfl,ready inside⟩
  · obtain ⟨l,hl,away⟩ := free_literal inside
    let t := Function.update a l.1 l.2
    refine ⟨t,?_,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,Function.update_self _ _ _⟩⟩
    intro v hv
    have different : v ≠ l.1 := fun eq => away (eq ▸ hv)
    exact Function.update_of_ne different _ _

theorem linear_patch {ns : Names} (small : ns.length ≤ 3) {a : Assignment} {r s : Clause Nat}
    (first : Genuine r) (second : Genuine s) (meet : LinearMeet r s)
    (rReady : Inside ns r → r.eval a = true) (sReady : Inside ns s → s.eval a = true) :
    ∃ t, SameOn ns t a ∧ r.eval t = true ∧ s.eval t = true := by
  by_cases rInside : Inside ns r
  · obtain ⟨t,same,sat⟩ := one_patch sReady
    exact ⟨t,same,(keeps_eval rInside same).trans (rReady rInside),sat⟩
  · by_cases sInside : Inside ns s
    · obtain ⟨t,same,sat⟩ := one_patch rReady
      exact ⟨t,same,sat,(keeps_eval sInside same).trans (sReady sInside)⟩
    · obtain ⟨l,hl,m,hm,offL,offM,distinct⟩ :=
        separate_free small first second meet rInside sInside
      let t := Function.update (Function.update a l.1 l.2) m.1 m.2
      refine ⟨t,?_ ,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩,(Clause.eval_eq_true_iff ..).mpr ⟨m,hm,?_⟩⟩
      · intro v hv
        have hl' : v ≠ l.1 := fun eq => offL (eq ▸ hv)
        have hm' : v ≠ m.1 := fun eq => offM (eq ▸ hv)
        simp [t,hl',hm']
      · simp [t,distinct]
      · simp [t]

private theorem flip_names (r : Clause Nat) : namesOf (r.map flip) = namesOf r := by
  simp [namesOf,ProjectionWidth.Unate.flip,List.map_map,Function.comp_def]

private theorem literal_hit {r : Clause Nat} {a : Assignment} {l : Literal Nat}
    (seen : l ∈ r) (yes : l.eval a = true) : r.eval a = true :=
  (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,(Literal.eval_eq_true_iff ..).mp yes⟩

theorem opposed_patch {ns : Names} {a : Assignment} {r : Clause Nat} (genuine : Genuine r)
    (first : Inside ns r → r.eval a = true) (second : Inside ns (r.map flip) → Clause.eval a (r.map flip) = true) :
    ∃ t, SameOn ns t a ∧ r.eval t = true ∧ Clause.eval t (r.map flip) = true := by
  classical
  by_cases whole : Inside ns r
  · have also : Inside ns (r.map flip) := by unfold Inside; rw [flip_names]; exact whole
    exact ⟨a,fun _ _ => rfl,first whole,second also⟩
  · obtain ⟨l,hl,free⟩ := free_literal whole
    have other : ∃ m ∈ r, m.1 ≠ l.1 := by
      by_contra! impossible
      have sub : namesOf r ⊆ [l.1] := by
        intro v hv
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
        simpa using impossible m hm
      have little := genuine.2.length_le_of_subset sub
      simp [namesOf,genuine.1] at little
    obtain ⟨m,hm,apart⟩ := other
    let t := Function.update a l.1 (if m.eval a then !l.2 else l.2)
    have held : m.eval t = m.eval a := by simp [t,Literal.eval,apart]
    have chosen : l.eval t = !(m.eval a) := by
      have eq (p q : Bool) : ((if p then !q else q) == q) = !p := by cases p <;> cases q <;> rfl
      simpa only [t,Literal.eval,Function.update_self] using eq (m.eval a) l.2
    refine ⟨t,?_,?_⟩
    · intro v hv
      have different : v ≠ l.1 := fun eq => free (eq ▸ hv)
      exact Function.update_of_ne different _ _
    · cases value : m.eval a
      · exact ⟨literal_hit hl (by simp [chosen,value]),
          literal_hit (l := flip m) (List.mem_map_of_mem hm) (by simp [eval_flip,held,value])⟩
      · exact ⟨literal_hit hm (held.trans value),
          literal_hit (l := flip l) (List.mem_map_of_mem hl) (by simp [eval_flip,chosen,value])⟩

theorem local_of_respects {f : Form} (linear : LinearRows f) {g : Equations} (taut : ∀ a, g.Holds a)
    {ns : Names} (small : ns.length ≤ 3) {a : Assignment} (good : Respects f ns a) :
    Local (g,f) ns a := by
  refine ⟨⟨a,taut a,fun _ _ => rfl⟩,?_⟩
  intro r hr s hs
  have patch : ∃ t, SameOn ns t a ∧ r.eval t = true ∧ s.eval t = true := by
    rcases linear.pairs r hr s hs with rfl | rfl | meet
    · obtain ⟨t,agrees,yes⟩ := one_patch (good r hr)
      exact ⟨t,agrees,yes,yes⟩
    · exact opposed_patch (linear.genuine r hr) (good r hr) (good _ hs)
    · exact linear_patch small (linear.genuine r hr) (linear.genuine s hs) meet (good r hr) (good s hs)
  obtain ⟨t,match',first,second⟩ := patch
  exact ⟨t,taut t,match',first,second⟩

private theorem no_inside_meet {ns : Names} (small : ns.length ≤ 3) {r s : Clause Nat}
    (first : Genuine r) (second : Genuine s) (readR : Inside ns r) (readS : Inside ns s)
    (meet : LinearMeet r s) : False := by
  have eqList {c : Clause Nat} (genuine : Genuine c) (read : Inside ns c) :
      (namesOf c).toFinset = ns.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      exact List.mem_toFinset.mpr (read (List.mem_toFinset.mp hv))
    · rw [List.toFinset_card_of_nodup genuine.2]
      exact (List.toFinset_card_le ns).trans (by simpa [namesOf,genuine.1] using small)
  have contained : namesOf r ⊆ namesOf s := by
    intro v hv
    have a := List.mem_toFinset.mpr hv
    rw [eqList first readR,← eqList second readS] at a
    exact List.mem_toFinset.mp a
  have full : (namesOf r).filter ((namesOf s).contains ·) = namesOf r :=
    List.filter_eq_self.mpr (fun v hv => List.contains_iff_mem.mpr (contained hv))
  change ((namesOf r).filter ((namesOf s).contains ·)).length ≤ 1 at meet
  rw [full] at meet
  simp [namesOf,first.1] at meet

private theorem respects_from_pair {f : Form} (linear : LinearRows f) {ns : Names} (small : ns.length ≤ 3)
    {r : Clause Nat} (seen : r ∈ f) (read : Inside ns r) {a : Assignment}
    (first : r.eval a = true) (second : Clause.eval a (r.map flip) = true) : Respects f ns a := by
  intro s hs inside
  rcases linear.pairs r seen s hs with rfl | rfl | meet
  · exact first
  · exact second
  · exact (no_inside_meet small (linear.genuine r seen) (linear.genuine s hs) read inside meet).elim

private theorem mixed_signs {r : Clause Nat} {a : Assignment} {l m : Literal Nat}
    (hl : l ∈ r) (hm : m ∈ r) (different : l.eval a ≠ m.eval a) :
    r.eval a = true ∧ Clause.eval a (r.map flip) = true := by
  cases h : l.eval a <;> cases k : m.eval a
  · exact (different (h.trans k.symm)).elim
  · exact ⟨literal_hit hm k,literal_hit (l := flip l) (List.mem_map_of_mem hl) (by simp [eval_flip,h])⟩
  · exact ⟨literal_hit hl h,literal_hit (l := flip m) (List.mem_map_of_mem hm) (by simp [eval_flip,k])⟩
  · exact (different (h.trans k.symm)).elim

private theorem three_literals {r : Clause Nat} (genuine : Genuine r) :
    ∃ x y z : Literal Nat, r = [x,y,z] ∧ x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
  obtain ⟨width,distinct⟩ := genuine
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> simp at width
  subst rest
  exact ⟨x,y,z,rfl,by simpa [namesOf,not_or,and_assoc] using distinct⟩

theorem linear_spans {f : Form} (linear : LinearRows f) {g : Equations} (taut : ∀ a, g.Holds a)
    (ns : Names) (small : ns.length ≤ 3) : Spans (g,f) ns (fun _ => True) := by
  classical
  intro P closed models a _
  by_cases has : ∃ r ∈ f, Inside ns r
  · obtain ⟨r,hr,read⟩ := has
    have pass (b : Assignment) (both : r.eval b = true ∧ Clause.eval b (r.map flip) = true) : P b :=
      models b (local_of_respects linear taut small (respects_from_pair linear small hr read both.1 both.2))
    by_cases both : r.eval a = true ∧ Clause.eval a (r.map flip) = true
    · exact pass _ both
    · obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := three_literals (linear.genuine r hr)
      have hx : x ∈ ([x,y,z] : Clause Nat) := by simp
      have hy : y ∈ ([x,y,z] : Clause Nat) := by simp
      have hz : z ∈ ([x,y,z] : Clause Nat) := by simp
      have sameX : x.eval a = z.eval a := Classical.byContradiction fun no => both (mixed_signs hx hz no)
      have sameY : y.eval a = z.eval a := Classical.byContradiction fun no => both (mixed_signs hy hz no)
      let u := Function.update a x.1 (!a x.1)
      let v := Function.update a y.1 (!a y.1)
      let w := Function.update u y.1 (!a y.1)
      have flipBit (d e : Bool) : ((!d) == e) = !(d == e) := by cases d <;> cases e <;> rfl
      have ux : x.eval u = !(x.eval a) := by simp [u,Literal.eval,flipBit]
      have uz : z.eval u = z.eval a := by simp [u,Literal.eval,Ne.symm xz]
      have vy : y.eval v = !(y.eval a) := by simp [v,Literal.eval,flipBit]
      have vz : z.eval v = z.eval a := by simp [v,Literal.eval,Ne.symm yz]
      have wx : x.eval w = !(x.eval a) := by simpa [w,Literal.eval,xy] using ux
      have wz : z.eval w = z.eval a := by simpa [w,Literal.eval,Ne.symm yz] using uz
      have differs (b : Bool) : (!b) ≠ b := by cases b <;> decide
      have goodU := pass u (mixed_signs hx hz (by rw [ux,uz,sameX]; exact differs _))
      have goodV := pass v (mixed_signs hy hz (by rw [vy,vz,sameY]; exact differs _))
      have goodW := pass w (mixed_signs hx hz (by rw [wx,wz,sameX]; exact differs _))
      have restore : (fun n => u n + v n + w n) = a := by
        funext n
        by_cases k : n = x.1 <;> by_cases j : n = y.1
        · exact (xy (k.symm.trans j)).elim
        · subst n
          simp only [u,v,w,Function.update_of_ne xy,Function.update_self]
          cases a x.1 <;> decide
        · subst n
          simp only [u,v,w,Function.update_of_ne (Ne.symm xy),Function.update_self]
          cases a y.1 <;> decide
        · simp only [u,v,w,Function.update_of_ne k,Function.update_of_ne j]
          cases a n <;> decide
      exact restore ▸ closed u v w goodU goodV goodW
  · apply models a
    apply local_of_respects linear taut small
    exact fun r hr read => (has ⟨r,hr,read⟩).elim

theorem linear_stays_tautological {f : Form} (linear : LinearRows f) : StaysTautological f :=
  fun _ taut e he => linear_spans linear taut e.vars (catalog_width he)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.Invariance
