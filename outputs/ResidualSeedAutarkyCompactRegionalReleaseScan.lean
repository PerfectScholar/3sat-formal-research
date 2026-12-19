import ResidualSeedAutarkyCompactRegionalRelease

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Release

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts partition partition_eval partition_body partition_binary)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open AutarkyWidth (rail Autarky)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private theorem core_zones (p : Parts) : (catalogue p).map Prod.fst = (Partial.prepare p).2 := by
  exact congrArg (fun q : Prepared => q.2) (views_head p)

theorem views_length (p : Parts) : (views p).length ≤ 1 + 3 * (sourceRegions p.2).length := by
  let all := catalogue p
  let zones := all.map Prod.fst
  have each : ∀ e ∈ all,(withSlice p.1 zones e).length ≤ 3 := by
    intro e he
    have hz : e.1 ∈ (Partial.prepare p).2 := by rw [← core_zones]; exact List.mem_map_of_mem he
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hz
    have count : e.1.2.2.length ≤ 3 := eq ▸ Partial.atRegion_slices_le p b
    by_cases flag : e.2 = true
    · simpa [withSlice,flag] using count
    · simp [withSlice,flag]
  have total := List.sum_le_sum (f := fun e => (withSlice p.1 zones e).length) (g := fun _ => 3) each
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm _ 3] at total
  have out : (all.flatMap (withSlice p.1 zones)).length ≤ 3 * (sourceRegions p.2).length := by
    simpa only [all,catalogue,List.length_map,List.length_flatMap] using total
  simpa only [views,all,zones,List.length_cons,Nat.add_comm _ 1] using Nat.add_le_add_left out 1

def tableCount (q : Prepared) : Nat :=
  1 + ((buildBank q).2.map fun panel => panel.2.length).sum

private theorem zone_count {p : Parts} {q : Prepared} (listed : q ∈ views p) :
    q.2.length ≤ (sourceRegions p.2).length := by
  rcases (views_membership p q).mp listed with rfl | ⟨b,bs,hb,cut,failed,s,hs,rfl⟩
  · simp [Partial.prepare]
  · exact (List.length_filter_le ..).trans (by simp [Partial.prepare])

private theorem view_table_count {p : Parts} {q : Prepared} (listed : q ∈ views p) :
    tableCount q ≤ 1 + 3 * (sourceRegions p.2).length := by
  have inside : q.2 ⊆ (Partial.prepare p).2 := by
    rcases (views_membership p q).mp listed with rfl | ⟨b,bs,hb,cut,failed,s,hs,rfl⟩
    · exact fun _ h => h
    · exact fun _ hz => (List.mem_filter.mp hz).1
  have perZone : ∀ z ∈ q.2,(phasePanel q.1 z).2.length ≤ 3 := by
    intro z hz
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (inside hz)
    simpa [phasePanel] using Partial.atRegion_slices_le p b
  have total := List.sum_le_sum (f := fun z => (phasePanel q.1 z).2.length) (g := fun _ => 3) perZone
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm _ 3] at total
  simp only [tableCount,buildBank,List.map_map,Function.comp_def]
  exact Nat.add_le_add_left (total.trans (Nat.mul_le_mul_left 3 (zone_count listed))) 1

theorem total_tables (p : Parts) :
    ((views p).map tableCount).sum ≤ (1 + 3 * (sourceRegions p.2).length)^2 := by
  let bound := 1 + 3 * (sourceRegions p.2).length
  have total := List.sum_le_sum (f := tableCount) (g := fun _ => bound)
    (fun _ used => view_table_count used)
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul] at total
  rw [pow_two]
  exact total.trans (Nat.mul_le_mul_right bound (views_length p))

def collect (banks : List Bank) (f : CNF Nat) : List Nat :=
  f.distinctVars.filter fun v => banks.any fun bank => live bank (rail (v,true)) || live bank (rail (v,false))

def found (f : CNF Nat) : List Nat :=
  let g := frame f
  if CoverSearch.widthThree g then collect ((views (partition g)).map buildBank) f else []

def FrameModel (f : CNF Nat) (a : Nat → Bool) : Prop :=
  (frame f).eval a = true ∧ Permitted (partition (frame f)) a

attribute [local irreducible] frame partition views

theorem found_iff {f : CNF Nat} {v : Nat} :
    v ∈ found f ↔ CoverSearch.widthThree (frame f) = true ∧ v ∈ f.vars ∧
      ∃ (b : Bool) (a : Nat → Bool),FrameModel f a ∧ a (rail (v,b)) = true := by
  let g := frame f
  let p := partition g
  by_cases width : CoverSearch.widthThree (frame f) = true
  · have shape : ∀ r ∈ g,r.length ≤ 3 := by
      simpa [CoverSearch.widthThree,List.all_eq_true] using width
    have zero := ((partition_eval shape (fun _ => false)).mp (Components.frame_zero f)).2
    have bit (n : Nat) : ((views p).map buildBank).any (fun bank => live bank n) = true ↔
        ∃ a : Nat → Bool,FrameModel f a ∧ a n = true := by
      apply (views_live_exact p zero (fun r hr => (partition_body g r hr).1) (partition_binary g) n).trans
      apply exists_congr
      intro a
      have whole : (p.1 ++ p.2).eval a = true ↔ g.eval a = true := by
        rw [CNF.eval_append,Bool.and_eq_true]
        exact (partition_eval shape a).symm
      rw [whole]
      exact and_assoc.symm
    simp only [found,ite_eq_left width,collect,List.mem_filter,CNF.mem_distinctVars,List.any_eq_true,Bool.or_eq_true]
    constructor
    · rintro ⟨used,bank,inBanks,on⟩
      obtain ⟨sign,lit⟩ : ∃ b : Bool,live bank (rail (v,b)) = true := by
        rcases on with h | h
        · exact ⟨true,h⟩
        · exact ⟨false,h⟩
      obtain ⟨a,model,active⟩ := (bit (rail (v,sign))).mp (List.any_eq_true.mpr ⟨bank,inBanks,lit⟩)
      exact ⟨width,used,sign,a,model,active⟩
    · rintro ⟨_,seen,b,a,model,on⟩
      obtain ⟨bank,among,lit⟩ := List.any_eq_true.mp ((bit (rail (v,b))).mpr ⟨a,model,on⟩)
      refine ⟨seen,bank,among,?_⟩
      cases b
      · exact Or.inr lit
      · exact Or.inl lit
  · simp [found,width]

theorem retains_locked (f : CNF Nat) : Partial.found f ⊆ found f := by
  intro v seen
  obtain ⟨width,used,b,a,⟨model,locked⟩,on⟩ := Partial.found_iff.mp seen
  exact found_iff.mpr ⟨width,used,b,a,⟨model,Or.inl locked⟩,on⟩

theorem found_certificate {f : CNF Nat} {v : Nat} (seen : v ∈ found f) :
    ∃ (d : Finset Nat) (a : Nat → Bool), v ∈ d ∧ d ⊆ (found f).toFinset ∧ Autarky f d a := by
  obtain ⟨width,appears,b,c,model,on⟩ := found_iff.mp seen
  have compiled : (compile f).eval c = true := (frame_model f c).symm.trans model.1
  refine ⟨decoded f c,value c,(decoded_mark compiled appears on).1,?_,decode_autarky compiled⟩
  intro x hx
  obtain ⟨present,marked⟩ := Finset.mem_filter.mp hx
  apply List.mem_toFinset.mpr
  apply found_iff.mpr
  rcases marked with yes | yes
  · exact ⟨width,List.mem_toFinset.mp present,true,c,model,yes⟩
  · exact ⟨width,List.mem_toFinset.mp present,false,c,model,yes⟩

def combined (f : CNF Nat) : List Nat := Paired.foundWith (CoverSearch.plan 2) f ++ found f

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (combined f) (SeedAutarky.step f)

theorem step_sublist_previous (f : CNF Nat) : (step f).Sublist (Partial.step f) := by
  apply Paired.erase_sublist_of_subset
  intro v h
  rcases List.mem_append.mp h with old | now
  · exact List.mem_append_left _ old
  · exact List.mem_append_right _ (retains_locked f now)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  apply Components.erase_seed_sat
  intro v hit
  have addCert {names : List Nat} (subset : names ⊆ combined f)
      (cert : ∃ (d : Finset Nat) (a : Nat → Bool),v ∈ d ∧ d ⊆ names.toFinset ∧ Autarky f d a) :
      ∃ (d : Finset Nat) (a : Nat → Bool),v ∈ d ∧ d ⊆ (combined f).toFinset ∧ Autarky f d a := by
    obtain ⟨d,a,hv,inside,safe⟩ := cert
    exact ⟨d,a,hv,fun _ hx => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp (inside hx))),safe⟩
  rcases List.mem_append.mp hit with earlier | here
  · exact addCert (fun _ h => List.mem_append_left _ h) (Components.local_certificate
      (fun _ => Paired.found_iff_with (fun ready => CoverSearch.plan_exact ready)) earlier)
  · exact addCert (fun _ h => List.mem_append_right _ h) (found_certificate here)

#print axioms views_length
#print axioms total_tables
#print axioms found_iff
#print axioms retains_locked
#print axioms found_certificate
#print axioms step_sublist_previous
#print axioms step_sat

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Release
