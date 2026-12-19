import ResidualAffineCoverGuardRankFourDirect

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (holds_append select_minimal)
open DistinctSupports (support)
open Linear (Nonzero query Pins pattern patch patch_relative make_pins pin_row)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross)

set_option maxRecDepth 12600
set_option maxHeartbeats 3100000

private theorem clause_size {c : Clause Nat} (shape : c.IsExactThreeDistinct) : (support c).card = 3 := by
  rw [support,List.toFinset_card_of_nodup shape.2,List.length_map,shape.1]

private theorem view_matches {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    {s : Finset Nat} (inside : support c ⊆ s)
    {a t : Assignment} (view : Pins s (relative a) t) :
    (make c).Holds t ↔ (make c).Holds a := by
  rw [make_pins shape t,make_pins shape a]
  unfold Pins
  exact forall₂_congr fun v hv => by rw [view v (inside hv)]

private theorem line_refutes {f : CNF Nat} {c d : Clause Nat} (hc : c ∈ f) (hd : d ∈ f)
    (cShape : c.IsExactThreeDistinct) (dShape : d.IsExactThreeDistinct)
    {h : Equations} {p : Nat} {a b : Assignment} (scopePivot : p ∈ support c ∪ support d)
    (sep : relative a p ≠ relative b p)
    (cA : (make c).Holds a) (dA : ¬ (make d).Holds a)
    (dB : (make d).Holds b) (cB : ¬ (make c).Holds b)
    (line : ∀ t : Assignment,h.Holds t ↔
      Pins (support c ∪ support d) (relative a) t ∨ Pins (support c ∪ support d) (relative b) t) :
    impossible (query f) h = true := by
  let q : Query := (h,(query f).2)
  let board := (AffineCoverClosure.close q).1
  have stable := AffineCoverClosure.close_stable q
  have within (x : Assignment) (on : board.Holds x) : h.Holds x :=
    (AffineCoverClosure.round_invariants q q.2.length).1 x on
  have cMem : make c ∈ q.2 := List.mem_map_of_mem hc
  have dMem : make d ∈ q.2 := List.mem_map_of_mem hd
  have cShown : AffineRelativeBasis.Presents board (make c) [⟨[0,p],relative a p⟩] := by
    intro x on
    simp only [AffineSystem.Holds,List.forall_mem_singleton,pin_row]
    rcases (line x).mp (within x on) with aCase | bCase
    · exact iff_of_true (aCase p scopePivot) ((view_matches cShape Finset.subset_union_left aCase).mpr cA)
    · exact iff_of_false (fun eq => sep (eq.symm.trans (bCase p scopePivot)))
        (fun hit => cB ((view_matches cShape Finset.subset_union_left bCase).mp hit))
  have dShown : AffineRelativeBasis.Presents board (make d) [⟨[0,p],relative b p⟩] := by
    intro x on
    simp only [AffineSystem.Holds,List.forall_mem_singleton,pin_row]
    rcases (line x).mp (within x on) with aCase | bCase
    · exact iff_of_false (fun eq => sep ((aCase p scopePivot).symm.trans eq))
        (fun hit => dA ((view_matches dShape Finset.subset_union_right aCase).mp hit))
    · exact iff_of_true (bCase p scopePivot) ((view_matches dShape Finset.subset_union_right bCase).mpr dB)
  have clash {r : Equations} {e : Eqn} (used : r ∈ q.2)
      (present : AffineRelativeBasis.Presents board r [e]) {x : Assignment}
      (on : board.Holds x) (bad : r.Holds x) : False := by
    have live : XORSAT.Satisfiable (r ++ board) := ⟨x,(holds_append ..).mpr ⟨bad,on⟩⟩
    have thin := select_minimal board r [e] live present
    have high : 1 < (AffineRelativeBasis.select board r).length := stable r used live
    simp only [List.length_singleton] at thin
    omega
  have dead : ¬ XORSAT.Satisfiable board := by
    rintro ⟨x,on⟩
    rcases (line x).mp (within x on) with left | right
    · exact clash cMem cShown on ((view_matches cShape Finset.subset_union_left left).mpr cA)
    · exact clash dMem dShown on ((view_matches dShape Finset.subset_union_right right).mpr dB)
  have no : XORSAT.solve board = false :=
    Bool.eq_false_of_not_eq_true (fun yes => dead ((XORSAT.solve_eq_true_iff _).mp yes))
  unfold impossible
  change (!XORSAT.solve (AffineCoverClosure.close (h ++ [],q.2)).1) = true
  rw [List.append_nil]
  change (!XORSAT.solve board) = true
  simp [no]

theorem pairFour_refutes {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nz : Nonzero f)
    {c d : Clause Nat} (hc : c ∈ f) (hd : d ∈ f) {g : Equations} (hit : pairFour (c,d) = some g) :
    rank [] g = 4 ∧ XORSAT.Satisfiable g ∧ impossible (query f) g = true := by
  have cShape := shape c hc
  have dShape := shape d hd
  obtain ⟨four,p,a,b,whereAt,sep,cA,dA,dB,cB,law⟩ :=
    pairFour_shape cShape dShape (clause_size cShape) (clause_size dShape) (nz c hc) (nz d hd) hit
  exact ⟨four,⟨a,(law a).mpr (Or.inl fun _ _ => rfl)⟩,
    line_refutes hc hd cShape dShape whereAt sep cA dA dB cB law⟩

theorem pairFour_fresh {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {c d : Clause Nat} (hc : c ∈ f) (hd : d ∈ f) {g : Equations} (hit : pairFour (c,d) = some g) :
    FreshFour f g := by
  have shape := CoveredPivot.Linear.exact_three linear
  have cShape := shape c hc
  have dShape := shape d hd
  obtain ⟨four,p,a,b,whereAt,sep,cA,dA,dB,cB,law⟩ :=
    pairFour_shape cShape dShape (clause_size cShape) (clause_size dShape) (nz c hc) (nz d hd) hit
  have aOn : g.Holds a := (law a).mpr (Or.inl fun _ _ => rfl)
  have bOn : g.Holds b := (law b).mpr (Or.inr fun _ _ => rfl)
  refine ⟨four,⟨a,aOn⟩,line_refutes hc hd cShape dShape whereAt sep cA dA dB cB law,?_⟩
  intro r used entails
  by_cases rc : r = c
  · exact cB (rc ▸ entails b bOn)
  · by_cases rd : r = d
    · exact dA (rd ▸ entails a aOn)
    · let s := support c ∪ support d
      have left := linear.2 r used c hc rc
      have right := linear.2 r used d hd rd
      have union : (support r ∩ s).card ≤ 2 := by
        change (support r ∩ (support c ∪ support d)).card ≤ 2
        rw [Finset.inter_union_distrib_left]
        have upper := Finset.card_union_le (support r ∩ support c) (support r ∩ support d)
        omega
      have enough := (linear.1 r used).2
      have subsetSplit := Finset.card_sdiff_add_card_inter (support r) s
      have spare : (support r \ s).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v,hv⟩ := spare
      obtain ⟨inScope,notS⟩ := Finset.mem_sdiff.mp hv
      let x := patch {v} (fun _ => !(pattern r v)) a
      have noZero : 0 ∉ ({v} : Finset Nat) := fun seen =>
        nz r used ((Finset.mem_singleton.mp seen) ▸ inScope)
      have still : Pins s (relative a) x := by
        intro name part
        have away : name ≠ v := fun eq => notS (eq ▸ part)
        simp [x,patch_relative noZero,away]
      have xOn : g.Holds x := (law x).mpr (Or.inl still)
      have opposite := (make_pins (shape r used) x).mp (entails x xOn) v inScope
      have clash : ∀ t : Bool, (!t) ≠ t := by decide
      exact clash (pattern r v)
        (by simpa only [x,patch_relative noZero,Finset.mem_singleton_self,ite_true] using opposite)

theorem findFour_sound {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {g : Equations} (hit : findFour f = some g) : FreshFour f g := by
  obtain ⟨p,used,yes⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨c,hc,other⟩ := List.mem_flatMap.mp used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp other
  exact pairFour_fresh linear nz hc hd yes

theorem findFour_complete {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    (sparse : ExpansionThrough f 4) {h : Equations} (known : FreshFour f h) :
    ∃ g,findFour f = some g := by
  obtain ⟨width,live,refuted,notCovered⟩ := known
  rcases rank_four_two_patterns linear nz sparse width live refuted with redundant | group
  · obtain ⟨c,hc,covers⟩ := redundant
    exact (notCovered c hc covers).elim
  · obtain ⟨c,hc,d,hd,apart,meet,_⟩ := group
    have shape := CoveredPivot.Linear.exact_three linear
    have cWidth := (linear.1 c hc).2
    have dWidth := (linear.1 d hd).2
    have count := Finset.card_union_add_card_inter (support c) (support d)
    have five : (support c ∪ support d).card = 5 := by omega
    have span : (mentions (c,d)).length = 5 := by
      rw [← List.toFinset_card_of_nodup (show (mentions (c,d)).Nodup from List.nodup_eraseDups _),
        mentions_support (shape c hc) (shape d hd),five]
    obtain ⟨_,made⟩ := pairFour_found (shape c hc) (shape d hd) cWidth meet span
    have inScan : (c,d) ∈ cross f := List.mem_flatMap.mpr ⟨c,hc,List.mem_map_of_mem hd⟩
    cases old : findFour f with
    | some g => exact ⟨g,rfl⟩
    | none =>
      have no : pairFour (c,d) = none := List.findSome?_eq_none_iff.mp old _ inScan
      rw [made] at no
      contradiction

theorem addFour_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) (nz : Nonzero f)
    (a : Assignment) :
    AffineCoverClosure.Holds (addFour f) a ↔ AffineCoverClosure.Holds (query f) a := by
  cases hit : findFour f with
  | none => simp [addFour,hit]
  | some g =>
    obtain ⟨p,used,yes⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨c,hc,inner⟩ := List.mem_flatMap.mp used
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp inner
    have refuted := (pairFour_refutes shape nz hc hd yes).2.2
    have avoids : AffineCoverClosure.Holds (query f) a → ¬ g.Holds a := impossible_sound refuted
    simp only [addFour,hit,Option.elim_some,AffineCoverClosure.Holds,List.forall_mem_cons]
    exact ⟨fun ⟨base,_,rest⟩ => ⟨base,rest⟩,fun on => ⟨on.1,avoids on,on.2⟩⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
