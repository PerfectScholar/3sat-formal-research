import ResidualWidthFreePivot

/-! Predict another variable's exact phase sizes from counts on the input to a projection. -/
namespace CanonicalResidual.WidthFreePivot

open Cslib.Logic.PL
open BoundedPivot (Input phase summary localRows outsideRows output)

def countAvoiding (f : CNF Nat) (keep : Literal Nat → Bool) : Nat :=
  f.countP (·.all keep)

theorem summary_countAvoiding (p : Input) (keep : Literal Nat → Bool) :
    countAvoiding (summary p) keep = countAvoiding (phase p false) keep * countAvoiding (phase p true) keep := by
  have both (r s : Clause Nat) : ((r ++ s).dedup).all keep = (r.all keep && s.all keep) := by
    rw [Bool.eq_iff_iff,Bool.and_eq_true,List.all_eq_true,List.all_eq_true,List.all_eq_true]
    simp only [List.mem_dedup,List.mem_append]
    exact ⟨fun h => ⟨fun l hl => h l (.inl hl),fun l hl => h l (.inr hl)⟩,
      fun ⟨h,g⟩ l hl => hl.elim (h l) (g l)⟩
  unfold countAvoiding summary PairProjection.disjoin CrossingProjection.resolve
  generalize phase p false = left
  generalize phase p true = right
  induction left with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.map_append,List.countP_append,ih,List.countP_map,
      Function.comp_def,both,List.countP_cons]
    cases r.all keep <;> simp [Nat.add_mul,Nat.add_comm]

private theorem phase_count_avoiding (p : Input) (b : Bool) :
    (phase p b).length + countAvoiding p.1 (fun l => l.1 != p.2) =
      countAvoiding p.1 (· != (p.2,b)) := by
  let test (r : Clause Nat) := decide ((p.2,b) ∉ r)
  have test_eq (r : Clause Nat) : r.all (· != (p.2,b)) = test r := by
    rw [Bool.eq_iff_iff,List.all_eq_true]
    simp only [test,decide_eq_true_eq,bne_iff_ne]
    exact ⟨fun h hit => h _ hit rfl,fun h l hit eq => h (eq ▸ hit)⟩
  have noTouch (r : Clause Nat) : (!PairProjection.touches (p.2,p.2) r) = r.all (fun l => l.1 != p.2) := by
    rw [Bool.eq_iff_iff,List.all_eq_true]
    constructor
    · intro missing l hl
      apply bne_iff_ne.mpr
      intro eq
      have touch : PairProjection.touches (p.2,p.2) r = true :=
        List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
      simp [touch] at missing
    · intro all
      have missing : PairProjection.touches (p.2,p.2) r = false := by
        apply Bool.eq_false_iff.mpr
        intro touch
        obtain ⟨l,hl,h⟩ := List.any_eq_true.mp touch
        have eq : l.1 = p.2 := by simpa using h
        exact bne_iff_ne.mp (all l hl) eq
      simp [missing]
  have outside_len : (outsideRows p).length = countAvoiding p.1 (fun l => l.1 != p.2) := by
    rw [countAvoiding,List.countP_eq_length_filter]
    change (p.1.filter (fun r => !PairProjection.touches (p.2,p.2) r)).length = _
    exact congrArg List.length (List.filter_congr fun r _ => noTouch r)
  have allOutside : ((outsideRows p).filter test) = outsideRows p := by
    apply List.filter_eq_self.mpr
    intro r hr
    apply decide_eq_true
    intro yes
    exact BoundedPivot.outside_notMem p (CNF.mem_vars.mpr ⟨r,hr,b,yes⟩)
  have split := (List.filter_append_perm (PairProjection.touches (p.2,p.2)) p.1).countP_eq test
  change ((localRows p) ++ outsideRows p).countP test = _ at split
  rw [List.countP_append,List.countP_eq_length_filter,List.countP_eq_length_filter,allOutside] at split
  have equal : countAvoiding p.1 (· != (p.2,b)) = p.1.countP test := by
    unfold countAvoiding
    exact congrArg (fun check => p.1.countP check) (funext test_eq)
  rw [← outside_len,phase,CNF.restrict,List.length_map,equal]
  exact split

private theorem phase_length_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    (phase (f ++ g,v) b).length = (phase (f,v) b).length + (phase (g,v) b).length := by
  simp [phase,CNF.restrict,PairProjection.localRows,BoundedPivot.endpoints,List.filter_append,List.map_append]

theorem output_phase_count (p : Input) (v : Nat) (b : Bool) :
    (phase (output p,v) b).length +
      countAvoiding (phase p false) (fun l => l.1 != v) * countAvoiding (phase p true) (fun l => l.1 != v) =
    (phase (outsideRows p,v) b).length +
      countAvoiding (phase p false) (· != (v,b)) * countAvoiding (phase p true) (· != (v,b)) := by
  have localCount := phase_count_avoiding (summary p,v) b
  change (phase (summary p,v) b).length + countAvoiding (summary p) (fun l => l.1 != v) =
    countAvoiding (summary p) (· != (v,b)) at localCount
  rw [summary_countAvoiding,summary_countAvoiding] at localCount
  rw [output,phase_length_append,Nat.add_assoc,localCount]

end CanonicalResidual.WidthFreePivot

#print axioms CanonicalResidual.WidthFreePivot.summary_countAvoiding
#print axioms CanonicalResidual.WidthFreePivot.output_phase_count
