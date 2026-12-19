import ResidualJointBoundaryUnateFourPrivateGrouping

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan

open Cslib.Logic.PL

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

theorem isolated_eq_self {ps : Catalog} : isolated ps = ps ↔ Independent ps := by
  constructor
  · intro same
    rw [← same]
    exact isolated_independent ps
  · intro h
    unfold isolated isolatedAgainst
    apply List.filter_eq_self.mpr
    intro p used
    cases touched : IncidenceAutarky.touch (pivots ps) (join p)
    · rfl
    · obtain ⟨l,hl,inside⟩ := List.any_eq_true.mp touched
      exact (h p used l hl (List.contains_iff_mem.mp inside)).elim

def allowed (p q : Packet) : Bool :=
  (p.1 != q.1) && ((isolated [p,q]).length == 2)

theorem allowed_exact {p q : Packet} :
    allowed p q = true ↔ p.1 ≠ q.1 ∧ Independent [p,q] := by
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨apart,size⟩
    have same := (isolated_sublist [p,q]).eq_of_length (show (isolated [p,q]).length = [p,q].length from size)
    exact ⟨apart,isolated_eq_self.mp same⟩
  · rintro ⟨apart,off⟩
    rw [isolated_eq_self.mpr off]
    exact ⟨apart,rfl⟩

def tryPair (f : CNF Nat) (p q : Packet) : Option (CNF Nat) :=
  if allowed p q then spliceBoard f [p,q] else none

theorem trial_exact {f g : CNF Nat} {p q : Packet} :
    tryPair f p q = some g ↔ allowed p q = true ∧ spliceBoard f [p,q] = some g := by
  unfold tryPair
  split <;> simp_all

def scanRight (d : ScanInput × Packet) : Option (CNF Nat) :=
  d.1.2.findSome? (tryPair d.1.1 d.2)

def scanBoth (d : ScanInput) : Option (CNF Nat) :=
  d.2.findSome? (fun p => scanRight (d,p))

def reduce (f : CNF Nat) : Option (CNF Nat) := scanBoth (f,catalog f)

private theorem found {d : ScanInput} {g : CNF Nat} (hit : scanBoth d = some g) :
    ∃ p ∈ d.2,∃ q ∈ d.2,tryPair d.1 p q = some g := by
  change d.2.findSome? (fun p => scanRight (d,p)) = some g at hit
  obtain ⟨_,p,_,left,rightHit,_⟩ := List.findSome?_eq_some_iff.mp hit
  change d.2.findSome? (tryPair d.1 p) = some g at rightHit
  obtain ⟨_,q,_,right,test,_⟩ := List.findSome?_eq_some_iff.mp rightHit
  exact ⟨p,by rw [left]; simp,q,by rw [right]; simp,test⟩

theorem scan_some {d : ScanInput} :
    (scanBoth d).isSome = true ↔ ∃ p ∈ d.2,∃ q ∈ d.2,(tryPair d.1 p q).isSome = true := by
  constructor
  · intro yes
    obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨p,hp,q,hq,hr⟩ := found hg
    exact ⟨p,hp,q,hq,Option.isSome_iff_exists.mpr ⟨g,hr⟩⟩
  · rintro ⟨p,hp,q,hq,hr⟩
    cases h : scanBoth d with
    | none =>
      change d.2.findSome? (fun p => scanRight (d,p)) = none at h
      have right := List.findSome?_eq_none_iff.mp h p hp
      change d.2.findSome? (tryPair d.1 p) = none at right
      rw [List.findSome?_eq_none_iff.mp right q hq] at hr
      contradiction
    | some g => rfl

theorem catalog_pivots (f : CNF Nat) : (pivots (catalog f)).Sublist f.distinctVars := by
  unfold catalog
  rw [gather_pivots]
  exact List.filter_sublist

theorem reduce_spec {f g : CNF Nat} (hit : reduce f = some g) :
    ∃ p ∈ catalog f,∃ q ∈ catalog f,
      p.1 ≠ q.1 ∧ Independent [p,q] ∧ Verified f [p,q] ∧ spliceBoard f [p,q] = some g := by
  obtain ⟨p,hp,q,hq,yes⟩ := found hit
  obtain ⟨okay,compiled⟩ := trial_exact.mp yes
  have ⟨apart,off⟩ := allowed_exact.mp okay
  refine ⟨p,hp,q,hq,apart,off,?_,compiled⟩
  intro r hr
  have sub : [p,q] ⊆ catalog f := by
    intro t ht
    rcases (show t = p ∨ t = q from by simpa using ht) with rfl | rfl
    · exact hp
    · exact hq
  exact gather_verified f _ r (sub hr)

theorem reduce_extend {f g : CNF Nat} (hit : reduce f = some g) :
    ∃ p ∈ catalog f,∃ q ∈ catalog f,p.1 ≠ q.1 ∧
      ∀ a : Assignment,ExtendsBy g {selectorName f} a ↔ ExtendsBy f (pivots [p,q]).toFinset a := by
  obtain ⟨p,hp,q,hq,apart,off,known,hg⟩ := reduce_spec hit
  exact ⟨p,hp,q,hq,apart,splice_exact known off hg⟩

theorem reduce_sat {f g : CNF Nat} (hit : reduce f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨_,_,_,_,_,off,known,hg⟩ := reduce_spec hit
  exact splice_sat known off hg

theorem reduce_width {f g : CNF Nat} (hit : reduce f = some g) (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨_,_,_,_,_,_,_,hg⟩ := reduce_spec hit
  exact splice_width hg width

theorem reduce_progress {f g : CNF Nat} (hit : reduce f = some g) :
    g.vars.toFinset.card + 1 ≤ f.vars.toFinset.card := by
  obtain ⟨p,hp,q,hq,apart,off,known,hg⟩ := reduce_spec hit
  have tags : pivots [p,q] ⊆ f.vars := by
    intro v seen
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp seen
    have raw : r ∈ catalog f := by
      rcases (show r = p ∨ r = q from by simpa using used) with rfl | rfl
      · exact hp
      · exact hq
    exact CNF.mem_distinctVars.mp ((catalog_pivots f).subset (List.mem_map_of_mem raw))
  exact splice_progress known off tags (by simpa [pivots] using apart) hg

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan
