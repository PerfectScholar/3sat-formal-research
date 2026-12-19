import ResidualSettledCirculantClosure

namespace CanonicalResidual.SettledCutBarriers

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open PhaseJoin.Cofactor
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem seed_hit seed_catalogued atSeed)
open OrdinaryBalancedBackdoor (packet separate same_group parts)

set_option maxRecDepth 24000
set_option maxHeartbeats 13000000

private theorem span_close_pair {n u v : Nat} (wide : 6 < n) (hv : v < n)
    (ordered : u < v) (distance : v ≤ u+3) :
    ∃ i < n, u ∈ span n i ∧ v ∈ span n i := by
  have hu : u < n := ordered.trans hv
  have choice : v = u+1 ∨ v = u+2 ∨ v = u+3 := by omega
  rcases choice with rfl | rfl | rfl
  · exact ⟨u,hu,span_seed hu,mem_span.mpr ⟨1,by decide,Nat.mod_eq_of_lt hv⟩⟩
  · let i := back n u 1
    have h : (i+1)%n = u := back_position wide hu (by decide)
    have eq : i+1 ≡ u [MOD n] := h.trans (Nat.mod_eq_of_lt hu).symm
    have more := eq.add_right 2
    change (i+1+2)%n = (u+2)%n at more
    rw [Nat.add_assoc,Nat.mod_eq_of_lt hv] at more
    exact ⟨i,Nat.mod_lt _ (by omega),mem_span.mpr ⟨1,by decide,h⟩,
      mem_span.mpr ⟨3,by decide,more⟩⟩
  · exact ⟨u,hu,span_seed hu,mem_span.mpr ⟨3,by decide,Nat.mod_eq_of_lt hv⟩⟩

private theorem group_contains_name {f : Formula} {v : Nat} (present : v ∈ f.distinctVars) :
    ∃ h ∈ ResidualProduct.groups f,v ∈ h := by
  have used : v ∈ Blocks.active (ResidualProduct.query f) := by
    simpa [ResidualProduct.query,Blocks.active] using present
  exact ⟨atSeed (ResidualProduct.query f) v,discover_mem.mpr (seed_catalogued used),seed_hit used⟩

private theorem cofactor_step {n u v : Nat} {pins h : List Nat}
    (wide : 6 < n) (listed : h ∈ ResidualProduct.groups (cofactor n pins))
    (inside : u ∈ h) (left : u ∉ pins) (right : v ∉ pins) (live : v < n)
    (ordered : u < v) (distance : v ≤ u+3) : v ∈ h := by
  obtain ⟨i,hi,ha,hb⟩ := span_close_pair wide live ordered distance
  have first : (u,true) ∈ signed true (trim n pins i) :=
    mem_signed.mpr ⟨mem_trim.mpr ⟨ha,left⟩,rfl⟩
  have second : (v,true) ∈ signed true (trim n pins i) :=
    mem_signed.mpr ⟨mem_trim.mpr ⟨hb,right⟩,rfl⟩
  have localRow : signed true (trim n pins i) ∈ localRows (cofactor n pins) h :=
    mem_local.mpr ⟨positive_row hi,(u,true),first,inside⟩
  exact ResidualProduct.row_lives_in_group listed localRow second

private theorem free_step {pins : List Nat} (cap : pins.length ≤ 2) (u : Nat) :
    ∃ j, u < j ∧ j ≤ u+3 ∧ j ∉ pins := by
  by_contra no
  have subset : [u+1,u+2,u+3] ⊆ pins := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    by_contra free
    exact no ⟨j,by omega,by omega,free⟩
  have clean : ([u+1,u+2,u+3] : List Nat).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,by simp⟩⟩
    · intro seen
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
      omega
    · intro seen
      have eq := List.mem_singleton.mp seen
      omega
  have count : 3 ≤ pins.length := clean.length_le_of_subset subset
  omega

private theorem cofactor_forward {n : Nat} {pins h : List Nat} (wide : 6 < n) (cap : pins.length ≤ 2)
    (listed : h ∈ ResidualProduct.groups (cofactor n pins)) {a b : Nat} (bound : a ≤ b)
    (aIn : a ∈ h) (bIn : b ∈ (cofactor n pins).distinctVars) : b ∈ h := by
  have walk (d : Nat) : ∀ a b : Nat, b-a = d → a ≤ b → a ∈ h →
      b ∈ (cofactor n pins).distinctVars → b ∈ h := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u v eq ordered inside target
      obtain ⟨hi,free⟩ := cofactor_vars.mp target
      have start := (cofactor_vars.mp (ResidualProduct.group_live listed inside)).2
      by_cases same : u = v
      · exact same ▸ inside
      by_cases close : v ≤ u+3
      · exact cofactor_step wide listed inside start free hi (by omega) close
      · obtain ⟨j,a,jump,available⟩ := free_step cap u
        have here := cofactor_step wide listed inside start available (by omega) a jump
        exact ih (v-j) (by omega) j v rfl (by omega) here target
  exact walk (b-a) a b rfl bound aIn bIn

private theorem cofactor_whole_group {n : Nat} {pins : List Nat} (wide : 6 < n)
    (cap : pins.length ≤ 2) :
    ∃ h ∈ ResidualProduct.groups (cofactor n pins), (cofactor n pins).distinctVars ⊆ h := by
  have hasName : ∃ v, v ∈ (cofactor n pins).distinctVars := by
    have count := cofactor_count n pins
    have positive : 0 < (cofactor n pins).distinctVars.length := by omega
    cases h : (cofactor n pins).distinctVars with
    | nil => simp [h] at positive
    | cons v _ => exact ⟨v,List.mem_cons_self⟩
  obtain ⟨h,listed,seed⟩ := group_contains_name (Nat.find_spec hasName)
  refine ⟨h,listed,fun v live => ?_⟩
  exact cofactor_forward wide cap listed (Nat.find_min' hasName live) seed live

theorem cofactor_single_packet {n : Nat} {pins : List Nat} (wide : 6 < n) (cap : pins.length ≤ 2) :
    separate (cofactor n pins) = some [packet (cofactor n pins)] := by
  let f := cofactor n pins
  obtain ⟨h,listed,whole⟩ := cofactor_whole_group wide cap
  have other (g : Names) (used : g ∈ ResidualProduct.groups f) : g = h := by
    obtain ⟨v,active,origin⟩ := Blocks.block_cases (discover_mem.mp used)
    have owned : v ∈ g := origin ▸ seed_hit active
    exact same_group used listed owned (whole (ResidualProduct.group_live used owned))
  have single : ResidualProduct.groups f = [h] := by
    have unique := ResidualProduct.groups_unique f
    cases hg : ResidualProduct.groups f with
    | nil =>
      have used : h ∈ ResidualProduct.groups f := listed
      rw [hg] at used
      exact (List.not_mem_nil used).elim
    | cons g gs =>
      have head : g = h := other g (hg.symm ▸ List.mem_cons_self)
      have tail : gs = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro k hk
        have same : k = h := other k (hg.symm ▸ List.mem_cons_of_mem _ hk)
        rw [hg,List.nodup_cons] at unique
        exact unique.1 (same.trans head.symm ▸ hk)
      simp [head,tail]
  have rows : localRows f h = f := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil r (cofactor_no_empty wide cap r hr)
    have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,l.eta ▸ seen⟩)
    exact (List.mem_filter.mp (mem_local.mpr ⟨hr,l,seen,whole live⟩)).2
  have check : ResidualProduct.noEmpty f = true := by
    simp [ResidualProduct.noEmpty]
    exact cofactor_no_empty wide cap
  change separate f = some [packet f]
  simp only [separate,check,ite_true,parts,single,List.map_cons,List.map_nil,rows]

#print axioms cofactor_single_packet

end CanonicalResidual.SettledCutBarriers
