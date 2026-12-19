import ResidualAffinePrivateDenialRun
import ResidualAffineScopeRestriction

/-! An exact private-bit projection can share the two banks of blocked
branches instead of materializing their Cartesian product. -/
namespace CanonicalResidual.AffinePrivateDenialPair.BranchBanks

open Cslib.Logic.PL Cslib.Complexity
open AffineDenialHullFeedback (Denials Models)
open AffineCertificate (fixEquation fix_holds)
open AffineRelativeBasis (holds_append)

abbrev Banks := Denials × (Denials × Denials)

def blocked (ds : Denials) (a : Nat → Bool) : Prop := ∃ d ∈ ds, d.Holds a

def pin (v : Nat) (b : Bool) (ds : Denials) : Denials :=
  ds.map (fun d => d.map (fixEquation v b))

def project (v : Nat) (ds : Denials) : Banks :=
  let active := touches v ds
  (parked v ds,(pin v false active,pin v true active))

def rejects (s : Banks) (a : Nat → Bool) : Prop :=
  blocked s.1 a ∨ blocked s.2.1 a ∧ blocked s.2.2 a

private theorem pin_exact (v : Nat) (b : Bool) (ds : Denials) (a : Nat → Bool) :
    blocked (pin v b ds) a ↔ blocked ds (Function.update a v b) := by
  have same (d : XORSAT.System) :
      AffineSystem.Holds (d.map (fixEquation v b)) a ↔ d.Holds (Function.update a v b) := by
    simp only [AffineSystem.Holds,List.forall_mem_map]
    exact forall_congr' (fun e => forall_congr' (fun _ => fix_holds v b e a))
  constructor
  · rintro ⟨d,used,model⟩
    obtain ⟨g,inInput,rfl⟩ := List.mem_map.mp used
    exact ⟨g,inInput,(same g).mp model⟩
  · rintro ⟨d,used,model⟩
    exact ⟨d.map (fixEquation v b),List.mem_map_of_mem used,(same d).mpr model⟩

private theorem parked_exact (v : Nat) (b : Bool) (ds : Denials) (a : Nat → Bool) :
    blocked (parked v ds) (Function.update a v b) ↔ blocked (parked v ds) a := by
  apply exists_congr
  intro d
  apply and_congr_right
  intro member
  have off : hit v d = false := by
    simpa only [Bool.not_eq_true'] using (List.mem_filter.mp member).2
  exact system_update (miss_free off) a b

private theorem blocked_partition (v : Nat) (ds : Denials) (a : Nat → Bool) :
    blocked ds a ↔ blocked (parked v ds) a ∨ blocked (touches v ds) a := by
  constructor
  · rintro ⟨d,used,model⟩
    cases found : hit v d with
    | false => exact .inl ⟨d,List.mem_filter.mpr ⟨used,by simp [found]⟩,model⟩
    | true => exact .inr ⟨d,List.mem_filter.mpr ⟨used,found⟩,model⟩
  · rintro (⟨d,used,model⟩ | ⟨d,used,model⟩)
    · exact ⟨d,(List.mem_filter.mp used).1,model⟩
    · exact ⟨d,(List.mem_filter.mp used).1,model⟩

theorem project_exact (v : Nat) (ds : Denials) (a : Nat → Bool) :
    rejects (project v ds) a ↔ ∀ b : Bool, blocked ds (Function.update a v b) := by
  simp only [rejects,project,pin_exact,Bool.forall_bool,
    blocked_partition v ds (Function.update a v false),
    blocked_partition v ds (Function.update a v true),parked_exact]
  tauto

theorem project_lifts (v : Nat) (ds : Denials) (a : Nat → Bool) :
    ¬ rejects (project v ds) a ↔ ∃ b : Bool, ¬ blocked ds (Function.update a v b) := by
  rw [project_exact]
  exact not_forall

theorem project_models {f : CNF Nat} {v : Nat} (free : v ∉ f.vars) (ds : Denials) :
    (∃ a, f.eval a = true ∧ ¬ rejects (project v ds) a) ↔ ∃ a, Models (f,ds) a := by
  have same (a : Nat → Bool) (b : Bool) :
      f.eval (Function.update a v b) = f.eval a := by
    apply CNF.eval_congr
    intro w hw
    have ne : w ≠ v := fun h => free (h ▸ hw)
    exact Function.update_of_ne ne b a
  constructor
  · rintro ⟨a,yes,lifts⟩
    obtain ⟨b,works⟩ := (project_lifts v ds a).mp lifts
    exact ⟨Function.update a v b,(same a b).trans yes,fun d hd h => works ⟨d,hd,h⟩⟩
  · rintro ⟨a,yes,all⟩
    refine ⟨a,yes,(project_lifts v ds a).mpr ⟨a v,?_⟩⟩
    rw [Function.update_eq_self]
    rintro ⟨d,used,holds⟩
    exact all d used holds

def arm (s : Banks) (b : Bool) : Denials :=
  s.1 ++ if b then s.2.2 else s.2.1

private theorem blocked_append (d e : Denials) (a : Nat → Bool) :
    blocked (d ++ e) a ↔ blocked d a ∨ blocked e a := by
  simp only [blocked,List.mem_append,or_and_right,exists_or]

theorem arm_exact (v : Nat) (ds : Denials) (a : Nat → Bool) (b : Bool) :
    blocked (arm (project v ds) b) a ↔ blocked ds (Function.update a v b) := by
  rw [blocked_partition v ds (Function.update a v b)]
  cases b <;> simp only [arm,project,ite_true,ite_false,Bool.false_eq_true,
    blocked_append,pin_exact,parked_exact]

def expand (s : Banks) : Denials :=
  s.1 ++ s.2.1.flatMap (fun l => s.2.2.map (fun r => l ++ r))

theorem expand_exact (s : Banks) (a : Nat → Bool) :
    blocked (expand s) a ↔ rejects s a := by
  unfold expand blocked rejects
  simp only [List.mem_append,or_and_right,exists_or,List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro (park | ⟨d,⟨l,hl,r,hr,rfl⟩,value⟩)
    · exact .inl park
    · obtain ⟨lo,hi⟩ := (holds_append _ _ _).mp value
      exact .inr ⟨⟨l,hl,lo⟩,r,hr,hi⟩
  · rintro (park | ⟨⟨l,hl,lo⟩,r,hr,hi⟩)
    · exact .inl park
    · exact .inr ⟨l ++ r,⟨l,hl,r,hr,rfl⟩,(holds_append _ _ _).mpr ⟨lo,hi⟩⟩

theorem expand_count (s : Banks) :
    (expand s).length = s.1.length + s.2.1.length * s.2.2.length := by
  rw [expand,List.length_append]
  congr 1
  generalize s.2.1 = lo
  induction lo with
  | nil => simp
  | cons d ds ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul]
    omega

theorem partition_counts (v : Nat) (ds : Denials) :
    (parked v ds).length + (touches v ds).length = ds.length ∧
    mass (parked v ds) + mass (touches v ds) = mass ds := by
  induction ds with
  | nil => simp [parked,touches,mass]
  | cons d ds ih =>
    rcases ih with ⟨count,rows⟩
    cases on : hit v d
    · simp only [parked,touches,List.filter_cons,on,Bool.not_false,ite_true,Bool.false_eq_true,ite_false] at *
      simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
    · simp only [parked,touches,List.filter_cons,on,Bool.not_true,ite_true,Bool.false_eq_true,ite_false] at *
      simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *
      omega

private theorem pin_mass (v : Nat) (b : Bool) (ds : Denials) : mass (pin v b ds) = mass ds := by
  simp [pin,mass,List.map_map,Function.comp_def]

theorem project_size (v : Nat) (ds : Denials) :
    let s := project v ds
    s.1.length + s.2.1.length + s.2.2.length ≤ 2 * ds.length ∧
    mass s.1 + mass s.2.1 + mass s.2.2 ≤ 2 * mass ds := by
  obtain ⟨count,rows⟩ := partition_counts v ds
  simp only [project,pin_mass]
  constructor
  · simp only [pin,List.length_map]
    omega
  · omega

#print axioms project_exact
#print axioms project_lifts
#print axioms project_models
#print axioms arm_exact
#print axioms expand_exact
#print axioms expand_count
#print axioms partition_counts
#print axioms project_size

end CanonicalResidual.AffinePrivateDenialPair.BranchBanks
