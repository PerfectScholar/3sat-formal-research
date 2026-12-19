import ResidualSignedStarOmission

/-! With both seed signs accounted for, use directed reachability on compulsory names. -/
namespace CanonicalResidual.SeedAutarky.OmissionGraph.Regions

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable
  (Rows Oracle vertices vertices_mem build path path_exact)

abbrev Reports := List (Lit × Report)
abbrev Graph := Names × Rows

def lookup (t : Reports) (p : Lit) : Report :=
  ((t.find? (fun e => e.1 == p)).map Prod.snd).getD (false,[])

def requires (t : Reports) (u v : Nat) : Bool :=
  !(allows (lookup t (u,false)) [v]) && !(allows (lookup t (u,true)) [v])

def implication (u v : Nat) : Clause Nat := [(u,false),(v,true)]

def hornOn (ns : Names) (t : Reports) : CNF Nat :=
  ns.flatMap fun u => (ns.filter (requires t u)).map (implication u)

def horn (f : CNF Nat) : CNF Nat := hornOn f.distinctVars (catalog f)

def setup (f : CNF Nat) : Graph := (f.distinctVars,(build (horn f)).2)

def reaches (g : Graph) (v w : Nat) : Bool := path g.2 (v,true) (w,true)

def region (g : Graph) (v : Nat) : Names := g.1.filter (reaches g v)

def regions (g : Graph) : List Names := (g.1.map (region g)).dedup

set_option maxHeartbeats 840000

private theorem lookup_mapped (ls : Marks) (assign : Lit → Report) (p : Lit) :
    lookup (ls.map (fun l => (l,assign l))) p =
      if p ∈ ls then assign p else (false,[]) := by
  induction ls with
  | nil => simp [lookup]
  | cons q rest ih =>
    by_cases eq : q = p
    · subst q
      simp [lookup]
    · have other : p ≠ q := Ne.symm eq
      simpa [lookup,List.find?_cons,eq,other] using ih

theorem lookup_catalog {f : CNF Nat} {p : Lit} (live : p.1 ∈ f.vars) :
    lookup (catalog f) p = starReport f p := by
  rw [catalog,lookup_mapped,ite_eq_left ((vertices_mem ..).mpr live)]

theorem requires_sound {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {d : Finset Nat} {a : Nat → Bool} {u v : Nat} (safe : Autarky f d a)
    (uLive : u ∈ f.vars) (uIn : u ∈ d) (edge : requires (catalog f) u v = true) : v ∈ d := by
  change (!(allows (lookup (catalog f) (u,false)) [v]) &&
    !(allows (lookup (catalog f) (u,true)) [v])) = true at edge
  rw [lookup_catalog (p := (u,false)) uLive,lookup_catalog (p := (u,true)) uLive] at edge
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at edge
  cases sign : a u
  · exact mandatory_name width safe (p := (u,false)) ⟨uIn,sign⟩ edge.1
  · exact mandatory_name width safe (p := (u,true)) ⟨uIn,sign⟩ edge.2

theorem horn_row {f : CNF Nat} {r : Clause Nat} :
    r ∈ horn f ↔ ∃ u ∈ f.distinctVars,∃ v ∈ f.distinctVars,
      requires (catalog f) u v = true ∧ r = implication u v := by
  simp only [horn,hornOn,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨u,hu,v,⟨hv,edge⟩,rfl⟩
    exact ⟨u,hu,v,hv,edge,rfl⟩
  · rintro ⟨u,hu,v,hv,edge,rfl⟩
    exact ⟨u,hu,v,⟨hv,edge⟩,rfl⟩

theorem support_models_horn {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {d : Finset Nat} {a : Nat → Bool} (safe : Autarky f d a) :
    (horn f).eval (fun n => decide (n ∈ d)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨u,uIn,v,_,edge,rfl⟩ := horn_row.mp hr
  by_cases chosen : u ∈ d
  · have right := requires_sound width safe (CNF.mem_distinctVars.mp uIn) chosen edge
    simp [implication,Clause.eval_cons,Literal.eval,right]
  · simp [implication,Clause.eval_cons,Literal.eval,chosen]

theorem reaches_exact {f : CNF Nat} {u v : Nat} :
    reaches (setup f) u v = true ↔ GuardImplicationTable.Path (horn f) (u,true) (v,true) :=
  path_exact (horn f) (u,true) (v,true)

theorem reaches_id (f : CNF Nat) (u : Nat) : reaches (setup f) u u = true :=
  reaches_exact.mpr Relation.ReflTransGen.refl

theorem reaches_trans {f : CNF Nat} {u v w : Nat}
    (uv : reaches (setup f) u v = true) (vw : reaches (setup f) v w = true) :
    reaches (setup f) u w = true :=
  reaches_exact.mpr ((reaches_exact.mp uv).trans (reaches_exact.mp vw))

theorem reaches_arc {f : CNF Nat} {u v : Nat} (uIn : u ∈ f.distinctVars) (vIn : v ∈ f.distinctVars)
    (edge : requires (catalog f) u v = true) : reaches (setup f) u v = true := by
  apply reaches_exact.mpr
  apply Relation.ReflTransGen.single
  exact ⟨implication u v,horn_row.mpr ⟨u,uIn,v,vIn,edge,rfl⟩,
    by simp [implication,Std.Sat.Literal.negate],by simp [implication],
    by simp [implication,Std.Sat.Literal.negate]⟩

theorem region_mem {f : CNF Nat} {u v : Nat} :
    v ∈ region (setup f) u ↔ v ∈ f.distinctVars ∧ reaches (setup f) u v = true := by
  exact List.mem_filter

theorem region_root {f : CNF Nat} {u : Nat} (live : u ∈ f.distinctVars) : u ∈ region (setup f) u :=
  region_mem.mpr ⟨live,reaches_id f u⟩

theorem region_forced {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {d : Finset Nat} {a : Nat → Bool} (safe : Autarky f d a)
    {u v : Nat} (seed : u ∈ d) (hit : v ∈ region (setup f) u) : v ∈ d := by
  have found := reaches_exact.mp (region_mem.mp hit).2
  have trueThere := CNF.eval_of_reach (support_models_horn width safe) found
    (show decide (u ∈ d) = true from decide_eq_true seed)
  exact of_decide_eq_true trueThere

theorem region_superset {f : CNF Nat} {u v : Nat} (seen : reaches (setup f) u v = true) :
    region (setup f) v ⊆ region (setup f) u :=
  fun _ hit => let ⟨live,how⟩ := region_mem.mp hit; region_mem.mpr ⟨live,reaches_trans seen how⟩

theorem region_same {f : CNF Nat} {u v : Nat}
    (uv : reaches (setup f) u v = true) (vu : reaches (setup f) v u = true) :
    region (setup f) u = region (setup f) v := by
  unfold region
  apply List.filter_congr
  intro n live
  apply Bool.eq_iff_iff.mpr
  exact ⟨reaches_trans vu,reaches_trans uv⟩

theorem mem_regions {f : CNF Nat} {ns : Names} :
    ns ∈ regions (setup f) ↔ ∃ u ∈ f.distinctVars,region (setup f) u = ns := by
  simp [regions,setup,List.mem_map]

def project (f : CNF Nat) (ns : Names) : CNF Nat :=
  (f.filter (UniformAutarky.touches ns)).map (fun r => r.filter (fun l => ns.contains l.1))

theorem project_exact (f : CNF Nat) (ns : Names) (a : Nat → Bool) :
    (project f ns).eval a = true ↔ Autarky f ns.toFinset a := by
  unfold project Autarky
  rw [CNF.eval_map_eq_true_iff]
  constructor
  · intro check r hr contact
    have touch := (UniformAutarky.touches_iff ..).mpr contact
    obtain ⟨l,used,value⟩ := (Clause.eval_eq_true_iff ..).mp (check r (List.mem_filter.mpr ⟨hr,touch⟩))
    exact ⟨l,(List.mem_filter.mp used).1,List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.mem_filter.mp used).2),value⟩
  · intro safe r hr
    have touch := (UniformAutarky.touches_iff ..).mp (List.mem_filter.mp hr).2
    obtain ⟨l,used,inside,value⟩ := safe r (List.mem_filter.mp hr).1 touch
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨l,List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr (List.mem_toFinset.mp inside)⟩,value⟩

theorem region_exact_support {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {v : Nat} (live : v ∈ f.distinctVars) :
    (project f (region (setup f) v)).Satisfiable ↔
      ∃ d : Finset Nat,∃ a : Nat → Bool,
        v ∈ d ∧ d ⊆ (region (setup f) v).toFinset ∧ Autarky f d a := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,a,List.mem_toFinset.mpr (region_root live),Finset.Subset.refl _,(project_exact ..).mp h⟩
  · rintro ⟨d,a,seed,sub,safe⟩
    have eq : d = (region (setup f) v).toFinset := Finset.Subset.antisymm sub
      (fun _ here => region_forced width safe seed (List.mem_toFinset.mp here))
    exact ⟨a,(project_exact ..).mpr (eq ▸ safe)⟩

end CanonicalResidual.SeedAutarky.OmissionGraph.Regions
