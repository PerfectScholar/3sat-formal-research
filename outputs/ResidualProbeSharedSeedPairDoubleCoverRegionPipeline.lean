import ResidualProbeSharedSeedPairDoubleCoverRegionNative
import ResidualProbeSharedSeedPairDoubleCoverSurplusClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def afterClosure (q : Tie.FixedPoint.Query) : Option (Option Tie.FixedPoint.Query × Option Tie.FixedPoint.Query) :=
  let reduced := close q.1
  if reduced.2 ≤ q.2 then prepare (reduced.1,q.2-reduced.2) else some (none,none)

theorem after_closure_exact {q : Tie.FixedPoint.Query}
    {children : Option Tie.FixedPoint.Query × Option Tie.FixedPoint.Query} (found : afterClosure q = some children) :
    Tie.FixedPoint.within q ↔
      (∃ r, children.1 = some r ∧ Tie.FixedPoint.within r) ∨
      (∃ r, children.2 = some r ∧ Tie.FixedPoint.within r) := by
  by_cases paid : (close q.1).2 ≤ q.2
  · have actual : prepare ((close q.1).1,q.2-(close q.1).2) = some children := by
      simpa only [afterClosure,ite_eq_left paid] using found
    rw [close_budget_exact q, and_iff_right paid]
    exact prepared_exact actual
  · have impossible : children = (none,none) := by
      simpa only [afterClosure,ite_eq_right paid,Option.some.injEq,eq_comm] using found
    rw [close_budget_exact q,impossible]
    simp [paid]

theorem closed_plan_has_margin_two {g : Edges} {p : RegionPlan} (found : plan (close g).1 = some p) : 2 ≤ p.1 :=
  (planned_margin_iff found 2).mp (close_margin_two g)

theorem loop_only_exact {g : Edges} (forced : ∀ v ∈ vertices g, (v,v) ∈ g) (k : Nat) :
    Tie.FixedPoint.within (g,k) ↔ (vertices g).length ≤ k := by
  have count : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  constructor
  · rintro ⟨t,hits,cap⟩
    have included : (vertices g).toFinset ⊆ t := by
      intro x seen
      have loop := forced x (List.mem_toFinset.mp seen)
      exact (hits (x,x) loop).elim id id
    exact (count ▸ Finset.card_le_card included).trans cap
  · intro room
    exact ⟨(vertices g).toFinset,fun e edge => .inl (List.mem_toFinset.mpr
      (vertices_iff.mpr ⟨e,edge,.inl rfl⟩)),count.symm ▸ room⟩

theorem after_closure_none_exact {q : Tie.FixedPoint.Query} (missing : afterClosure q = none) :
    Tie.FixedPoint.within q ↔ (close q.1).2+(vertices (close q.1).1).length ≤ q.2 := by
  let g := (close q.1).1
  have paid : (close q.1).2 ≤ q.2 := by
    by_contra notPaid
    simp [afterClosure,notPaid] at missing
  have planStops : plan g = none := by
    have actual : prepare (g,q.2-(close q.1).2) = none := by simpa [afterClosure,paid,g] using missing
    exact Option.map_eq_none_iff.mp actual
  have one : SurplusAtLeast g 1 := by
    intro i h live iIn hIn apart links
    exact (Nat.add_le_add_left (by decide : 1 ≤ 2) i.card).trans (close_margin_two q.1 live iIn hIn apart links)
  have fixed := (checked_one_iff_fixed g).mp ((margin_check_exact g 1).mpr one)
  have forced (v : Nat) (live : v ∈ vertices g) : (v,v) ∈ g := by
    by_contra absent
    have present := plan_exists fixed live absent
    simp [planStops] at present
  rw [close_budget_exact q,and_iff_right paid,loop_only_exact forced]
  change (vertices g).length ≤ q.2-(close q.1).2 ↔ (close q.1).2+(vertices g).length ≤ q.2
  omega

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Es := encList (encPair N N)
private abbrev Q := encPair Es N
private abbrev P := encPair Es U
private abbrev O := encOption (encPair (encOption Q) (encOption Q))

theorem after_closure_poly : ComputableInPolyTime afterClosure Q O := by
  let source := fst Q P
  let packet := snd Q P
  let charge := unary_to_binary.comp packet.snd'
  let paid := binary_le' charge source.snd'
  let remainder := binary_sub' source.snd' charge
  let discoverChild := prepare_poly.comp (packet.fst'.prod remainder)
  let run := paid.ite discoverChild (const (some (none,none)))
  exact (run.comp (id'.prod (close_poly.comp (fst Es N)))).of_enc_eq
    (fun q => by by_cases fits : (close q.1).2 ≤ q.2 <;> simp [afterClosure,fits])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
