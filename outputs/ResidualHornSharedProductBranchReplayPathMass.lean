import ResidualHornSharedProductBranchReplayUniform

/-! Untouched path intervals impose independent necessary tests on uniform affine samples. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Bits Covered extend worlds restrict_world)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins)

set_option maxHeartbeats 2450000
set_option maxRecDepth 19000

private def pinnedIntervals (ps : Pins) : Finset Nat := (ps.map fun l => l.1 / 4).toFinset

def untouched (k : Nat) (ps : Pins) : Finset Nat := Finset.range k \ pinnedIntervals ps

theorem untouched_card_lower (k : Nat) (ps : Pins) : k - ps.length ≤ (untouched k ps).card := by
  have size : (pinnedIntervals ps).card ≤ ps.length := by
    simpa [pinnedIntervals] using List.toFinset_card_le (ps.map fun l => l.1 / 4)
  rw [untouched,Finset.card_sdiff,Finset.card_range]
  exact Nat.sub_le_sub_left ((Finset.card_le_card Finset.inter_subset_left).trans size) _

private def endpoint {k : Nat} {ps : Pins} (i : ↥(untouched k ps) × Bool) : Nat :=
  if i.2 then 4*i.1.val+2 else 4*i.1.val+1

private theorem endpoint_injective (k : Nat) (ps : Pins) :
    Function.Injective (endpoint (k := k) (ps := ps)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ same
  have loc : (i : Nat) = (j : Nat) := by
    cases b <;> cases c <;> simp only [endpoint,Bool.false_eq_true,ite_false,ite_true] at same <;> omega
  have ij : i = j := Subtype.ext loc
  subst j
  have bc : b = c := by
    cases b <;> cases c <;> simp_all [endpoint]
  subst c
  rfl

private theorem free_in_untouched {k : Nat} {ps : Pins} {i v : Nat} (hi : i ∈ untouched k ps)
    (pos : 4*i+1 ≤ v ∧ v ≤ 4*i+2) : Free (path (4*k)) ps v := by
  have clear : i ∉ pinnedIntervals ps := (Finset.mem_sdiff.mp hi).2
  have no {u : Nat} {b : Bool} (zone : u / 4 = i) (seen : (u,b) ∈ ps) : False :=
    clear (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u,b),seen,zone⟩))
  constructor <;> apply Bool.eq_false_iff.mpr
  · intro cold
    exact no (by omega) (List.contains_iff_mem.mp cold)
  · intro hot
    rcases (forced_exact ..).mp hot with pin | ⟨u,pin,adjacent⟩
    · exact no (by omega) pin
    · have near := path_adjacent adjacent
      exact no (by omega) pin

private theorem selected_edge {k : Nat} {ps : Pins} (i : ↥(untouched k ps)) :
    (endpoint (i,false),endpoint (i,true)) ∈ path (4*k) := by
  have below := Finset.mem_range.mp (Finset.mem_sdiff.mp i.property).1
  exact List.mem_map.mpr ⟨4*i.val+1,List.mem_range.mpr (by omega),rfl⟩

private theorem path_loopless (n : Nat) : Loopless (path n) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact Nat.ne_of_lt (Nat.lt_succ_self i)

noncomputable def successfulWorlds (es : Edges) (s : Finset Nat) (F : Equations) : Finset (Bits s) := by
  classical exact (worlds s F).filter fun w => Cover es (readback (extend s w))

private theorem mem_successful {es : Edges} {s : Finset Nat} {F : Equations} {w : Bits s} :
    w ∈ successfulWorlds es s F ↔ w ∈ worlds s F ∧ Cover es (readback (extend s w)) := by
  classical simp [successfulWorlds]

theorem untouched_mass_bound {k : Nat} {ps : Pins} {s : Finset Nat} {F : Equations}
    (ok : Coherent (path (4*k)) ps) (keeps : Keeps (path (4*k)) ps F) (covered : Covered s F)
    (names : ∀ v ∈ coordinateNames (frame (path (4*k))),single v ∈ s) :
    (successfulWorlds (path (4*k)) s F).card * 4 ^ (untouched k ps).card ≤
      (worlds s F).card * 3 ^ (untouched k ps).card := by
  classical
  let I := ↥(untouched k ps)
  let origin : I × Bool → Nat := endpoint
  have openBits (i : I × Bool) : Free (path (4*k)) ps (origin i) := by
    obtain ⟨i,b⟩ := i
    apply free_in_untouched i.property
    cases b <;> simp [origin,endpoint]
  have scope (i : I × Bool) : single (origin i) ∈ s := by
    obtain ⟨i,b⟩ := i
    cases b
    · exact names _ (left_named (selected_edge i))
    · exact names _ (right_named (selected_edge i))
  let eqs := liftReads origin scope
  have onto := free_pair_observation ok (path_loopless _) keeps covered origin (endpoint_injective k ps) scope openBits
  have counted := count_observations onto (allowedPatterns I)
  have subset : successfulWorlds (path (4*k)) s F ⊆ (worlds s F).filter (fun w => observe eqs w ∈ allowedPatterns I) := by
    intro w hw
    obtain ⟨on,covers⟩ := mem_successful.mp hw
    apply Finset.mem_filter.mpr
    refine ⟨on,mem_allowedPatterns.mpr (fun i => ?_)⟩
    have bit (j : I × Bool) : w (eqs j) = readback (extend s w) (origin j) := by
      simp [eqs,liftReads,readback,extend,scope j]
    have pair : observe eqs w i = (readback (extend s w) (origin (i,false)),
        readback (extend s w) (origin (i,true))) := Prod.ext (bit (i,false)) (bit (i,true))
    rw [pair]
    exact covers _ (selected_edge i)
  have bound := (Nat.mul_le_mul_right _ (Finset.card_le_card subset)).trans counted.le
  simpa only [card_allowedPatterns,Fintype.card_coe,I] using bound

private theorem weaken_exponent {success total m d : Nat} (le : d ≤ m)
    (bound : success * 4^m ≤ total * 3^m) : success * 4^d ≤ total * 3^d := by
  obtain ⟨gap,rfl⟩ := Nat.exists_eq_add_of_le le
  have scaled : 4^gap * (success * 4^d) ≤ 4^gap * (total * 3^d) := by
    calc
      _ = success * 4^(d+gap) := by rw [pow_add]; ac_rfl
      _ ≤ total * 3^(d+gap) := bound
      _ = 3^gap * (total * 3^d) := by rw [pow_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

theorem path_uniform_mass_bound {k : Nat} {ps : Pins} {s : Finset Nat} {F : Equations}
    (ok : Coherent (path (4*k)) ps) (keeps : Keeps (path (4*k)) ps F) (covered : Covered s F)
    (names : ∀ v ∈ coordinateNames (frame (path (4*k))),single v ∈ s) :
    (successfulWorlds (path (4*k)) s F).card * 4 ^ (k - ps.length) ≤
      (worlds s F).card * 3 ^ (k - ps.length) :=
  weaken_exponent (untouched_card_lower k ps) (untouched_mass_bound ok keeps covered names)

theorem single_anchor_uniform_mass {k u : Nat} (used : u ∈ coordinateNames (frame (path (4*k)))) (b : Bool) :
    let p := frame (path (4*k))
    let s := (ProductAnchors.boardNames p).toFinset
    let F := ProductAnchors.branch (ProductAnchors.prepare p) (ProductClosure.close p) u b
    (worlds s F).Nonempty ∧ (successfulWorlds (path (4*k)) s F).card * 4 ^ (k-1) ≤
      (worlds s F).card * 3 ^ (k-1) := by
  let es := path (4*k)
  let p := frame es
  let s := (ProductAnchors.boardNames p).toFinset
  let F := ProductAnchors.branch (ProductAnchors.prepare p) (ProductClosure.close p) u b
  have ok := single_coherent (path_bipartite (4*k)) u b
  have kept := branch_keeps used b
  have locality := ProductAnchors.branch_scope (ProductAnchors.prepare_scoped p) (ProductAnchors.initial_scope p) used b
  have covered : Covered s F := fun e he v hv => List.mem_toFinset.mpr (locality e he hv)
  have names (v : Nat) (hv : v ∈ coordinateNames p) : single v ∈ s :=
    List.mem_toFinset.mpr (List.mem_append_right _ (ProductAnchors.single_mem hv))
  obtain ⟨z,on,_⟩ := free_projection_surjective ok (path_loopless _) kept [] (by simp) (fun _ => false)
  exact ⟨⟨_,restrict_world covered on⟩,by simpa using path_uniform_mass_bound ok kept covered names⟩

theorem single_anchor_uniform_fraction {k u : Nat} (used : u ∈ coordinateNames (frame (path (4*k)))) (b : Bool) :
    let p := frame (path (4*k))
    let s := (ProductAnchors.boardNames p).toFinset
    let F := ProductAnchors.branch (ProductAnchors.prepare p) (ProductClosure.close p) u b
    ((successfulWorlds (path (4*k)) s F).card : ℚ) / (worlds s F).card ≤ (3/4 : ℚ) ^ (k-1) := by
  dsimp only
  obtain ⟨live,count⟩ := single_anchor_uniform_mass used b
  have positive := Finset.card_pos.mpr live
  rw [div_pow,div_le_div_iff₀ (by exact_mod_cast positive) (by positivity),mul_comm ((3 : ℚ) ^ (k-1))]
  exact_mod_cast count

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier
