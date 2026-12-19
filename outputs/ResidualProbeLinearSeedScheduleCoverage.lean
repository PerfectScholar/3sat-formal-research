import ResidualProbeLinearSeedScheduleNative
import ResidualProbeSupportClosureCoverage

namespace CanonicalResidual.Probe.SupportClosure.LinearSeeds

open Cslib.Logic.PL DistinctSupports
open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation

set_option maxHeartbeats 800000

private def target (b : Bool) : Clause Nat := [(0,false),(1,false),(2,b)]
private def pinsFor (b : Bool) : Clause Nat := [(0,true),(1,true),(2,b)]
private def start : Clause Nat := [(0,false),(1,false),(3,true)]
private def link : Clause Nat := [(0,false),(2,false),(4,true)]

private theorem seed_scheduled {f : CNF Nat} (first : start ∈ f) (second : link ∈ f) : [0,1,2] ∈ schedule f := by
  have reaches : 2 ∈ nearby (HornPair.adjacency f) start := by
    apply nearby_iff.mpr
    refine ⟨0,?_,link,second,?_,?_⟩ <;> decide
  have initial : [0,1,2] ∈ raw f := raw_iff.mpr ⟨start,first,0,by decide,1,by decide,2,reaches,rfl⟩
  have selected : ([0,1,2] : Names) ∈ (raw f).filter (fun s => s.dedup.length == 3) :=
    List.mem_filter.mpr ⟨initial,rfl⟩
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨[0,1,2],selected,rfl⟩)

private theorem seen_target {f : CNF Nat} (scheduled : [0,1,2] ∈ schedule f) (b : Bool)
    (conflict : Probe.scan 0 (f.restrictList (pinsFor b)) = true) : target (!b) ∈ learn f := by
  have marked : pinsFor b ∈ assignments [0,1,2] := by cases b <;> decide
  have focused : Probe.scan 0 ((focus (f,[0,1,2])).restrictList (pinsFor b)) = true := by
    have seedPlacement : ∀ l ∈ pinsFor b,l.1 ∈ ([0,1,2] : Names) := assignments_seeded (by rfl) _ marked
    exact (scan_focus_eq (f,[0,1,2]) (pinsFor b) seedPlacement).trans conflict
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  refine ⟨[0,1,2],scheduled,List.mem_map.mpr ⟨pinsFor b,List.mem_filter.mpr ⟨marked,focused⟩,rfl⟩⟩

theorem finds_previous_linear_core (n : Nat) : target false ∈ learn (padded true n) := by
  have first : start ∈ core true := by decide
  have second : link ∈ core true := by decide
  have scheduled := seed_scheduled (f := padded true n) (List.mem_append_left _ first) (List.mem_append_left _ second)
  have res := padded_original_pattern true n
  have onlyLast := congrArg (fun bs : List Bool => bs.getD 7 false) res
  have conflicts : Probe.scan 0 ((padded true n).restrictList (pinsFor true)) = true := by
    change Probe.scan 0 ((padded true n).restrictList (pinsFor true)) = true at onlyLast
    exact onlyLast
  exact seen_target scheduled true conflicts

def staged : CNF Nat := core true ++
  [[(3,false),(2,true),(6,true)],[(0,false),(6,false),(7,true)],
    [(1,false),(6,false),(8,true)],[(7,false),(8,false),(2,true)]]

theorem staged_linear : HornPair.LinearThree staged := by
  unfold HornPair.LinearThree
  decide +kernel

theorem staged_both_conflicts : Probe.scan 0 (staged.restrictList (pinsFor true)) = true ∧
    Probe.scan 0 (staged.restrictList (pinsFor false)) = true := ⟨rfl,rfl⟩

theorem staged_learns_both : target false ∈ fresh staged ∧ target true ∈ fresh staged := by
  have scheduled := seed_scheduled (f := staged) (by decide) (by decide)
  exact ⟨List.mem_filter.mpr ⟨seen_target scheduled true staged_both_conflicts.1,rfl⟩,
    List.mem_filter.mpr ⟨seen_target scheduled false staged_both_conflicts.2,rfl⟩⟩

theorem staged_yields_binary : [(0,false),(1,false)] ∈ Subsuming.shorten (strengthen staged) := by
  let f := strengthen staged
  have row₀ : target false ∈ f := List.mem_append_right _ staged_learns_both.1
  have row₁ : target true ∈ f := List.mem_append_right _ staged_learns_both.2
  have last : Subsuming.available f (target false) (2,false) = true :=
    Subsuming.available_iff.mpr ⟨target true,row₁,by decide,fun _ h => h⟩
  have noFirst : Subsuming.available f (target false) (0,false) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    let a (v : Nat) := ([1,2,5] : List Nat).contains v
    have full : f.eval a = true := (strengthens_exact staged a).trans (by decide)
    have impossible := Subsuming.removal_sound hit (a := a) (by decide) full
    exact Bool.false_ne_true impossible
  have noSecond : Subsuming.available f (target false) (1,false) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    let a (v : Nat) := ([0,2,4] : List Nat).contains v
    have full : f.eval a = true := (strengthens_exact staged a).trans (by decide)
    have impossible := Subsuming.removal_sound hit (a := a) (by decide) full
    exact Bool.false_ne_true impossible
  have chosen : Subsuming.chosen f (target false) = some (2,false) := by
    change [(0,false),(1,false),(2,false)].find? (Subsuming.available f (target false)) = some (2,false)
    rw [List.find?_cons,noFirst,List.find?_cons,noSecond,List.find?_cons,last]
  have trimmed : Subsuming.trim f (target false) = [(0,false),(1,false)] := by
    rw [Subsuming.trim,chosen]
    rfl
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨target false,row₀,trimmed⟩)

end CanonicalResidual.Probe.SupportClosure.LinearSeeds
