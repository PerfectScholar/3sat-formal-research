import ResidualScopeGuardStarPooledUnits
import ResidualScopeGuardStarLinearEncoding

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits

open Cslib.Logic.PL Cslib.Complexity
open LinearEncoding (Indexed packet original address read)

private def relit (name : Nat → Nat) (l : Literal Nat) : Literal Nat := (name l.1,l.2)

private theorem relabel_binary {f g : CNF Nat} {name : Nat → Nat} (sub : f.relabel name ⊆ g) :
    (base f).relabel name ⊆ base g := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨old,small⟩ := List.mem_filter.mp hd
  refine List.mem_filter.mpr ⟨sub (List.mem_map_of_mem old),?_⟩
  simpa only [LocalBinary.isBinary,Clause.relabel,List.length_map] using small

private theorem targets_relabel {f g : CNF Nat} {name : Nat → Nat} (sub : f.relabel name ⊆ g)
    {r : Clause Nat} {l : Literal Nat} (hit : l ∈ targets (GuardImplicationTable.build (base f)) r) :
    relit name l ∈ targets (GuardImplicationTable.build (base g)) (r.relabel name) := by
  obtain ⟨hl,dom⟩ := targets_iff.mp hit
  apply targets_iff.mpr
  refine ⟨List.mem_map_of_mem hl,?_⟩
  intro k hk a bModel kTrue
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  have model : (base f).eval (a ∘ name) = true := by
    rw [← CNF.eval_relabel]
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp bModel c (relabel_binary sub hc)
  exact dom j hj (a ∘ name) model kTrue

theorem compress_relabel_subset {f g : CNF Nat} {name : Nat → Nat} (sub : f.relabel name ⊆ g) :
    (compress f).relabel name ⊆ compress g := by
  intro r used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  obtain ⟨c,hc,found⟩ := List.mem_flatMap.mp hq
  refine List.mem_flatMap.mpr ⟨c.relabel name,sub (List.mem_map_of_mem hc),?_⟩
  by_cases small : c.length ≤ 2
  · have eq : q = c := by simpa [compressRow,LocalBinary.isBinary,small] using found
    simp [eq,compressRow,LocalBinary.isBinary,Clause.relabel,small]
  · have pick : q ∈ (targets (GuardImplicationTable.build (base f)) c).map (fun l => [l]) := by
      simpa [compressRow,LocalBinary.isBinary,small] using found
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pick
    obtain ⟨v,b⟩ := l
    simpa [compressRow,LocalBinary.isBinary,Clause.relabel,small,relit] using
      (List.mem_map_of_mem (f := fun l => [l]) (targets_relabel sub hl))

theorem refute_relabel_mono {f g : CNF Nat} {name : Nat → Nat} (sub : f.relabel name ⊆ g)
    (yes : refute f = true) : refute g = true := by
  have combined : (f ++ compress f : CNF Nat).relabel name ⊆ g ++ compress g := by
    intro r used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    rcases List.mem_append.mp hc with hf | after
    · exact List.mem_append_left _ (sub (List.mem_map_of_mem hf))
    · exact List.mem_append_right _ (compress_relabel_subset sub (List.mem_map_of_mem after))
  apply (refute_iff g).mpr
  rintro ⟨a,model⟩
  apply (refute_iff f).mp yes
  refine ⟨a ∘ name,?_⟩
  rw [← CNF.eval_relabel]
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (compress_relabel_subset combined hr)

private theorem relit_eq {name : Nat → Nat} (inj : Function.Injective name)
    (l : Literal Nat) (v : Nat) (b : Bool) : relit name l = (name v,b) ↔ l = (v,b) := by
  simp only [relit,Prod.ext_iff]
  exact and_congr_left fun _ => inj.eq_iff

private theorem restrict_relabel_subset {f g : CNF Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (sub : f.relabel name ⊆ g) (v : Nat) (b : Bool) :
    (f.restrict v b).relabel name ⊆ g.restrict (name v) b := by
  intro r used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  obtain ⟨c,hc,absent,rfl⟩ := CNF.mem_restrict.mp hq
  apply CNF.mem_restrict.mpr
  refine ⟨c.relabel name,sub (List.mem_map_of_mem hc),?_,?_⟩
  · intro forbidden
    obtain ⟨l,hl,hit⟩ := List.mem_map.mp forbidden
    exact absent ((relit_eq inj l v b).mp hit ▸ hl)
  · change (c.map (relit name)).filter (· ≠ (name v,!b)) =
      (c.filter (· ≠ (v,!b))).map (relit name)
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro l _
    simpa only [Function.comp_apply,decide_eq_decide] using not_congr (relit_eq inj l v (!b))

private theorem demo_phases (b : Bool) :
    refute (HornPair.badPhase HornPair.demo (0,1,false) b) = true := by
  cases b <;> decide +kernel

theorem detects_demo_image {g : CNF Nat} {name : Nat → Nat} (inj : Function.Injective name)
    (inside : HornPair.demo.relabel name ⊆ g) : detects g (name 0,name 1,false) = true := by
  have both (b : Bool) : refute (HornPair.badPhase g (name 0,name 1,false) b) = true := by
    apply refute_relabel_mono (name := name) ?_ (demo_phases b)
    exact restrict_relabel_subset inj (restrict_relabel_subset inj inside 0 b)
      1 (!(SignedPropagationSubstitution.signedValue b false))
  exact Bool.and_eq_true_iff.mpr ⟨both false,both true⟩

private theorem detects_equality_comm {f : CNF Nat} {u v : Nat} (ne : u ≠ v) :
    detects f (u,v,false) = detects f (v,u,false) := by
  have swap (b : Bool) : HornPair.badPhase f (u,v,false) b = HornPair.badPhase f (v,u,false) (!b) := by
    cases b <;> simpa [HornPair.badPhase,SignedPropagationSubstitution.signedValue] using
      (Probe.restrict_comm f ne _ _)
  simp [detects,swap,Bool.and_comm]

theorem encoded_copies_merge {f : CNF Nat} {p : Indexed} (hp : p ∈ f.zipIdx) {j : Nat} (hj : j < 3) :
    HornPair.representative (LinearEncoding.encode f) (edges (LinearEncoding.encode f)) (original (read p j).1) =
      HornPair.representative (LinearEncoding.encode f) (edges (LinearEncoding.encode f)) (address p.2 j 1) := by
  let g := LinearEncoding.encode f
  let name := LinearEncoding.rename p j
  have inj : Function.Injective name := LinearEncoding.rename_injective p j
  have inside : HornPair.demo.relabel name ⊆ g := by
    intro r hr
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr hj,show r ∈ packet p j from hr⟩)⟩
  have ne : name 0 ≠ name 1 := fun h => Nat.zero_ne_one (inj h)
  have found := detects_demo_image inj inside
  have live (v : Nat) (hv : v ∈ HornPair.demo.vars) : name v ∈ g.vars := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
    exact CNF.mem_vars.mpr ⟨r.relabel name,inside (List.mem_map_of_mem hr),b,List.mem_map_of_mem hl⟩
  have select (u v : Nat) (hu : u ∈ g.vars) (hv : v ∈ g.vars) (lt : u < v)
      (yes : detects g (u,v,false) = true) :
      HornPair.representative g (edges g) u = HornPair.representative g (edges g) v := by
    have h : (u,v,false) ∈ edges g :=
      List.mem_filter.mpr ⟨(HornPair.pair_iff ..).mpr
        ⟨CNF.mem_distinctVars.mpr hu,CNF.mem_distinctVars.mpr hv,lt⟩,yes⟩
    exact HornPair.same_representative h hu
  have h0 := live 0 (by decide +kernel)
  have h1 := live 1 (by decide +kernel)
  change HornPair.representative g (edges g) (name 0) = HornPair.representative g (edges g) (name 1)
  rcases lt_or_gt_of_ne ne with low | high
  · exact select _ _ h0 h1 low found
  · exact (select _ _ h1 h0 high ((detects_equality_comm ne).symm.trans found)).symm

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits
