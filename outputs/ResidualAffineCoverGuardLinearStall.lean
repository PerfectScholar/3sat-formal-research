import ResidualAffineCoverGuardLinearStable

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Linear

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (select)
open DistinctSupports (support)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (make relative guess guess_make)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (implies implies_exact)

set_option maxRecDepth 11500
set_option maxHeartbeats 2200000

def Reserves (f : CNF Nat) : Prop :=
  ∀ c ∈ f, ∀ d ∈ f, ∃ r ∈ f, Disjoint (support r) (support c ∪ support d)

private theorem disjoint_left {s t u : Finset Nat} (apart : Disjoint s (t ∪ u)) :
    Disjoint s t := apart.mono_right Finset.subset_union_left

private theorem disjoint_right {s t u : Finset Nat} (apart : Disjoint s (t ∪ u)) :
    Disjoint s u := apart.mono_right Finset.subset_union_right

private theorem spare_new {c r : Clause Nat} (size : (support c).card = 3)
    (apart : Disjoint (support r) (support c)) : r ≠ c := by
  intro eq
  subst r
  have empty := disjoint_self.mp apart
  simp [empty] at size

private theorem patch_put {s : Finset Nat} (nz : 0 ∉ s) (b a : Assignment) :
    Pins s b (patch s b a) := fun v hv => by simp [patch_relative nz,hv]

private theorem patch_keep {s t : Finset Nat} (nz : 0 ∉ s) (apart : Disjoint s t)
    {a bits : Assignment} (on : Pins t bits a) (new : Assignment) :
    Pins t bits (patch s new a) := by
  intro v hv
  have outside : v ∉ s := fun hs => (Finset.disjoint_left.mp apart) hs hv
  simpa [patch_relative nz,outside] using on v hv

private theorem restrict_live {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {c r : Clause Nat} (hc : c ∈ f) (hr : r ∈ f) (apart : Disjoint (support r) (support c))
    (a : Assignment) :
    let b := patch (support r) (pattern r) (patch (support c) (pattern c) a)
    (make c).Holds b ∧ (make r).Holds b := by
  dsimp only
  have cshape := CoveredPivot.Linear.exact_three linear c hc
  have rshape := CoveredPivot.Linear.exact_three linear r hr
  exact ⟨(make_pins cshape _).mpr (patch_keep (nz r hr) apart (patch_put (nz c hc) _ _) _),
    (make_pins rshape _).mpr (patch_put (nz r hr) _ _)⟩

private theorem eligible_spare {f : CNF Nat} (linear : HornPair.LinearThree f)
    {c r : Clause Nat} (hc : c ∈ f) (hr : r ∈ f) (apart : Disjoint (support r) (support c)) :
    make r ∈ AffineCoverLeaf.strip (query f).2 (make c) := by
  have fresh := spare_new (linear.1 c hc).2 apart
  have neq : make r ≠ make c := fun eq => fresh
    ((guess_make (CoveredPivot.Linear.exact_three linear r hr)).symm.trans
      ((congrArg guess eq).trans (guess_make (CoveredPivot.Linear.exact_three linear c hc))))
  exact List.mem_filter.mpr ⟨List.mem_map_of_mem hr, by simp [neq]⟩

theorem leaf_stalls {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    (reserve : Reserves f) {h : Equations} (universal : ∀ a : Assignment,h.Holds a) :
    AffineCoverLeaf.leaf (h,(query f).2) = none := by
  cases found : AffineCoverLeaf.leaf (h,(query f).2) with
  | none => rfl
  | some move =>
    obtain ⟨child,parent,law⟩ := AffineCoverLeaf.leaf_spec found
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp child
    rcases parent with bottom | p
    · obtain ⟨r,hr,gap⟩ := reserve c hc c hc
      have apart := disjoint_left gap
      let a : Assignment := fun _ => false
      let b := patch (support r) (pattern r) (patch (support c) (pattern c) a)
      have models : (make c).Holds b ∧ (make r).Holds b := restrict_live linear nz hc hr apart a
      have others := eligible_spare linear hc hr apart
      rw [eq] at others
      have bad := law _ others b (universal b) (eq ▸ models.1) models.2
      rw [bottom] at bad
      simp [AffineCoverLeaf.bottom,AffineSystem.Holds,AffineEquation.Holds] at bad
    · obtain ⟨p,neqP⟩ := List.mem_filter.mp p
      obtain ⟨d,hd,ed⟩ := List.mem_map.mp p
      have diff : d ≠ c := by
        intro same
        subst d
        simp [← ed,← eq] at neqP
      have freeness : (support d \ support c).Nonempty := by
        have cut := Finset.card_sdiff_add_card_inter (support d) (support c)
        have count := linear.2 d hd c hc diff
        have full := (linear.1 d hd).2
        exact Finset.card_pos.mp (by omega)
      obtain ⟨v,hv⟩ := freeness
      obtain ⟨used,free⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨r,hr,gap⟩ := reserve c hc d hd
      have rc := disjoint_left gap
      have rd := disjoint_right gap
      have outside : v ∉ support r := fun hit => Finset.disjoint_left.mp rd hit used
      have pos : v ≠ 0 := fun zero => nz d hd (zero ▸ used)
      let a := patch {v} (fun _ => !(pattern d v)) (fun _ => false)
      let b := patch (support r) (pattern r) (patch (support c) (pattern c) a)
      have models : (make c).Holds b ∧ (make r).Holds b := restrict_live linear nz hc hr rc a
      have avoids : ¬ (make d).Holds b := by
        intro hf
        have hit := (make_pins (CoveredPivot.Linear.exact_three linear d hd) b).mp hf v used
        have zero : 0 ∉ ({v} : Finset Nat) := by simpa [eq_comm] using pos
        have no : relative b v = !(pattern d v) := by
          simp [b,a,patch_relative (nz r hr),patch_relative (nz c hc),patch_relative zero,outside,free]
        rw [no] at hit
        have neq : ∀ bit : Bool, (!bit) ≠ bit := by decide
        exact neq _ hit
      have others := eligible_spare linear hc hr rc
      rw [eq] at others
      exact (avoids (ed ▸ law _ others b (universal b) (eq ▸ models.1) models.2)).elim

theorem envelope_universal {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    (reserve : Reserves f) (nonempty : f ≠ []) (a : Assignment) :
    (AffineCoverEnvelope.envelope (query f)).Holds a := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil f nonempty
  obtain ⟨r,hr,gap⟩ := reserve c hc c hc
  have apart := disjoint_left gap
  have inside := pair_into (CoveredPivot.Linear.exact_three linear c hc)
    (CoveredPivot.Linear.exact_three linear r hr) (nz c hc) (nz r hr) a (by
      intro v hv
      exact (Finset.disjoint_left.mp apart (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1).elim)
  apply guard_least [] (make c,make r) _ ?_ a inside
  intro b base hit
  apply AffineCoverEnvelope.envelope_contains
  rcases hit with left | right
  · exact ⟨base,make c,List.mem_map_of_mem hc,left⟩
  · exact ⟨base,make r,List.mem_map_of_mem hr,right⟩

private theorem close_universal {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {h : Equations} (universal : ∀ a : Assignment,h.Holds a) :
    AffineCoverClosure.close (h,(query f).2) = (h,(query f).2) := by
  have board : ∀ a : Assignment,h.Holds a ↔ Pins ∅ (fun _ => false) a := by
    intro a
    simp [universal a,Pins]
  have stable := stable_pins linear nz board (by simp)
  let q : Query := (h,(query f).2)
  have none : AffineCoverClosure.pick q = none := (AffineCoverClosure.no_pick _).mpr (by
    intro d hd
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hd
    let a := patch (support c) (pattern c) (fun _ => false)
    have hit := (make_pins (CoveredPivot.Linear.exact_three linear c hc) a).mpr (patch_put (nz c hc) _ _)
    have live : XORSAT.Satisfiable (d ++ h) :=
      ⟨a,(AffineRelativeBasis.holds_append ..).mpr ⟨eq ▸ hit,universal a⟩⟩
    exact ⟨live,stable d hd live⟩)
  have fixed : AffineCoverClosure.advance q = q := by simp [AffineCoverClosure.advance,none]
  exact Function.iterate_fixed fixed q.2.length

private theorem leaf_run_stalls {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    (reserve : Reserves f) (nonempty : f ≠ []) {h : Equations} (universal : ∀ a : Assignment,h.Holds a) :
    AffineCoverLeaf.run (h,(query f).2) = none := by
  let q : Query := (h,(query f).2)
  have noLeaf : AffineCoverLeaf.leaf q = none := leaf_stalls linear nz reserve universal
  have fixed : AffineCoverLeaf.advance (AffineCoverLeaf.initial q) = AffineCoverLeaf.initial q := by
    simp [AffineCoverLeaf.advance,AffineCoverLeaf.initial,q] at noLeaf ⊢
    rw [noLeaf]
    rfl
  have swept : AffineCoverLeaf.sweep q = AffineCoverLeaf.initial q := Function.iterate_fixed fixed q.2.length
  have alive : XORSAT.solve h = true := (XORSAT.solve_eq_true_iff _).mpr ⟨_,universal (fun _ => false)⟩
  have pending : (AffineCoverLeaf.sweep q).1.2.isEmpty = false := by
    rw [swept]
    simp [AffineCoverLeaf.initial,q,query,nonempty]
  change AffineCoverLeaf.run q = none
  have yes : XORSAT.solve q.1 = true := alive
  simp only [AffineCoverLeaf.run,yes,ite_true,pending,Bool.false_eq_true,ite_false]

theorem previous_stalls {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    (reserve : Reserves f) (nonempty : f ≠ []) : AffineCoverClosure.run (query f) = none := by
  let h := AffineCoverEnvelope.envelope (query f)
  have openH : ∀ a : Assignment,h.Holds a := envelope_universal linear nz reserve nonempty
  have inside : implies ((query f).1,h) = true := (implies_exact ..).mpr fun a _ => openH a
  have previous : AffineCoverClosure.close (h,(query f).2) = (h,(query f).2) :=
    close_universal linear nz openH
  have stalls := leaf_run_stalls linear nz reserve nonempty openH
  change (if implies ((query f).1,h) then AffineCoverLeaf.run (AffineCoverClosure.close (h,(query f).2))
    else some true) = none
  simp [inside,previous,stalls]

theorem run_stalls {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    (reserve : Reserves f) (nonempty : f ≠ []) : run (query f) = none := by
  have learned := learn_empty linear nz
  have same : strengthen (query f) = query f := by simp [strengthen,learned]
  have closed : AffineCoverClosure.close (query f) = query f :=
    close_universal linear nz (by simp [AffineSystem.Holds])
  have alive : XORSAT.solve (query f).1 = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨fun _ => false,by simp [query,AffineSystem.Holds]⟩
  have remaining : (query f).2.isEmpty = false := by simp [query,nonempty]
  simp [run,improve,finish,previous_stalls linear nz reserve nonempty,same,closed,alive,remaining]

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Linear
