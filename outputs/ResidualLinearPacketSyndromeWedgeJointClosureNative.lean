import ResidualLinearPacketSyndromeWedgeJointClosure
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Joint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2100000
set_option maxRecDepth 11000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev W := encPair N E
private abbrev Ws := encList W
private abbrev Q := encPair encBoard Ws
private abbrev P := encPair E B
private abbrev O := encOption P
private abbrev C := encPair W (encPair B B)
private abbrev Cs := encList C

private theorem tags_poly : ComputableInPolyTime tags Q Cs :=
  (AutarkyProfile.dedup_poly C).comp ((map normalize_poly).comp signatures_poly)

theorem select_poly : ComputableInPolyTime select Q O := by
  let env := encPair Cs C
  let context := fst env C
  have inner : ComputableInPolyTime (fun a : List Tag × Tag => a.1.findSome? (fuse a.2)) env O :=
    findSome_poly (fst Cs C)
      (fuse_poly.comp (context.snd'.prod (snd env C)))
  have whole : ComputableInPolyTime (fun ts : List Tag => ts.findSome? (fun a => ts.findSome? (fuse a))) Cs O :=
    findSome_poly id' inner
  exact whole.comp tags_poly

theorem advance_poly : ComputableInPolyTime advance Q Q := by
  let s := fst Q P
  let e := snd Q P
  let appended := listAppend' s.fst' (cons' e (const ([] : Board)))
  let next := Feedback.close_poly.comp (appended.prod s.snd')
  apply (optionElimWithInput (body := fun (q : Query) e => Feedback.close (appendOne q e))
    select_poly id' next).of_enc_eq
  intro q
  unfold advance
  cases select q <;> rfl

private theorem tag_names {q : Query} {a : Tag} (ha : a ∈ tags q) :
    wedgeNames a.1 ⊆ names q := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ha)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  let ps := Contraction.table (names q) q.1
  intro v hv
  have inRow : v ∈ (wedgeNames w).map (fun k => (Contraction.lookup ps k).1) :=
    (order_perm (signature ps w)).mem_iff.mp hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp inRow
  exact Feedback.lookup_supported (pins := q.1)
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,hu⟩))

theorem advance_names (q : Query) : names (advance q) ⊆ names q := by
  unfold advance
  split <;> rename_i hit
  · exact fun _ h => h
  · rename_i pin
    obtain ⟨a,ha,_,_,fused⟩ := pairs_spec.mp (List.mem_dedup.mp (select_sound hit))
    obtain ⟨left,right,_,_⟩ := fuse_names fused
    have prior : names (appendOne q pin) ⊆ names q := by
      intro v hv
      rcases List.mem_append.mp hv with fromPin | fromWedge
      · obtain ⟨p,used,inside⟩ := List.mem_flatMap.mp fromPin
        rcases List.mem_append.mp used with old | added
        · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,old,inside⟩)
        · obtain rfl := List.mem_singleton.mp added
          rcases List.mem_cons.mp inside with rfl | last
          · exact tag_names ha left
          · obtain rfl := List.mem_singleton.mp last
            exact tag_names ha right
      · exact List.mem_append_right _ fromWedge
    intro v hv
    exact prior ((Feedback.rounds_geometry (appendOne q pin) q.2.length).2.2 hv)

theorem rounds_geometry (q : Query) (n : Nat) :
    let out := (advance^[n]) (Feedback.close q)
    Feedback.step out = out ∧ out.2.Sublist q.2 ∧ weight out ≤ weight q ∧ names out ⊆ names q := by
  induction n with
  | zero =>
    have geo := Feedback.rounds_geometry q q.2.length
    refine ⟨Feedback.close_fixed q,geo.1,?_,geo.2.2⟩
    have rows := geo.1.length_le
    have mass := geo.2.1
    change (Feedback.close q).2.length ≤ q.2.length at rows
    change (Feedback.close q).1.length + (Feedback.close q).2.length ≤ q.1.length + q.2.length at mass
    change weight (Feedback.close q) ≤ weight q
    unfold weight
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨advance_stable ih.1,(advance_sublist _).trans ih.2.1,
      (advance_weight ih.1).trans ih.2.2.1,
      fun _ hv => ih.2.2.2 (advance_names _ hv)⟩

private def capacity (n : Nat) : Nat := 2*(2*n*(2*(6*n+4)+1))+1+n

theorem rounds_bits (q : Query) (n : Nat) :
    (Q ((advance^[n]) (Feedback.close q))).length ≤ capacity (Q q).length := by
  let st := (advance^[n]) (Feedback.close q)
  have inv := rounds_geometry q n
  have bound : st.1.length ≤ 2*(Q q).length := by
    have mass : q.1.length + q.2.length ≤ (Q q).length := Feedback.count_le_bits q
    have weighted : weight st ≤ weight q := inv.2.2.1
    unfold weight at weighted
    omega
  exact Feedback.query_bits inv.2.1 inv.2.2.2 bound

theorem close_poly : ComputableInPolyTime close Q Q := by
  let input : PolyBounded (fun q : Query => (Q q).length) (fun q => (Q q).length) := PolyBounded.self
  have crown := (PolyBounded.const 2).mul input
  have entry := ((PolyBounded.const 6).mul input).add (.const 4)
  have frame := ((PolyBounded.const 2).mul entry).add (.const 1)
  have bound : PolyBounded (fun q : Query => (Q q).length) (fun q => capacity (Q q).length) :=
    (((PolyBounded.const 2).mul (crown.mul frame)).add (.const 1)).add input
  let fuel := (unary_div_const 2).comp ((length_list W).comp (snd encBoard Ws))
  exact iterate fuel Feedback.close_poly advance_poly bound (fun q n _ => rounds_bits q n)

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) :=
  attempt_poly.comp close_poly

attribute [local irreducible] solve menusFor in
theorem solveCNF_poly : ComputableInPolyTime solveCNF (encPair encCNF encBoard) (encOption B) := by
  unfold solveCNF Feedback.fromCNF
  let rows := (map fromMenu_poly).comp (menusFor_poly.comp (fst encCNF encBoard))
  exact solve_poly.comp ((snd encCNF encBoard).prod rows)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Joint
