import ResidualColourOrientationFeedbackBoundary

namespace CanonicalResidual.ColourApexFold.OrientationFeedback

open Cslib.Logic.PL Cslib.Complexity
open SquareParity (label)

set_option maxHeartbeats 1250000

theorem selected_entails {g : Graph} {o : Offer} (learned : select g (survey g).2 = some o) :
    ∀ bits, (board g).Holds bits → (pathRow (ApexLift.bound g) o.1 o.2).Holds bits := by
  unfold select at learned
  cases first : ((offers g).zip (survey g).2).find? Prod.snd with
  | none => simp [first] at learned
  | some p =>
    have eq : p.1 = o := by simpa [first] using learned
    have bit : p.2 = true := List.find?_some (p := Prod.snd) first
    have same : p = (o,true) := Prod.ext eq bit
    have used : (o,true) ∈ (offers g).zip (survey g).2 := same ▸ List.mem_of_find?_eq_some first
    obtain ⟨i,hi,pair⟩ := List.mem_iff_getElem.mp used
    have limits := (Nat.lt_min.mp (by simpa only [List.length_zip] using hi) :
      i < (offers g).length ∧ i < (survey g).2.length)
    rw [List.getElem_zip] at pair
    obtain ⟨atOffer,atTrue⟩ := Prod.mk.inj pair
    have input : (offers g)[i]? = some o := by rw [List.getElem?_eq_getElem limits.1,atOffer]
    have yes : (survey g).2[i]? = some true := by rw [List.getElem?_eq_getElem limits.2,atTrue]
    obtain ⟨r,listed,certified⟩ := (AffineSharedElimination.run_replies (batch g) i).mp yes
    have sameRow : r = pathRow (ApexLift.bound g) o.1 o.2 := by
      change ((offers g).map (fun t => pathRow (ApexLift.bound g) t.1 t.2))[i]? = some r at listed
      rw [List.getElem?_map,input,Option.map_some] at listed
      exact (Option.some.inj listed).symm
    exact sameRow ▸ certified

private theorem distinct_path_labels {n u v w : Nat} (hu : u < n) (hv : v < n) (hw : w < n)
    (different : u ≠ v) : label n u w ≠ label n w v := by
  intro eq
  have hu' : max u w < n := max_lt hu hw
  have hv' : max w v < n := max_lt hw hv
  obtain ⟨lowU,highU⟩ := ApexLift.label_read (u := min u w) hu'
  obtain ⟨lowV,highV⟩ := ApexLift.label_read (u := min w v) hv'
  have lo : min u w = min w v := by rw [← lowU,← lowV,← label,← label,eq]
  have hi : max u w = max w v := by rw [← highU,← highV,← label,← label,eq]
  have totalU : min u w + max u w = u+w := by omega
  have totalV : min w v + max w v = w+v := by omega
  omega

theorem empty_board_countermodel {g : Graph} {o : Offer} (used : o ∈ offers g) (empty : board g = []) :
    ∃ bits, (board g).Holds bits ∧ ¬ (pathRow (ApexLift.bound g) o.1 o.2).Holds bits := by
  obtain ⟨⟨⟨u,v⟩,w⟩,same⟩ := o
  obtain ⟨candidate,hw,_,_⟩ := offer_facts used
  obtain ⟨hu,hv,order,_⟩ := PairQuotient.mem_candidates.mp candidate
  let n := ApexLift.bound g
  let l := label n u w
  let r := label n w v
  let row := pathRow n ((u,v),w) same
  have separate : l ≠ r := distinct_path_labels (ApexLift.below_bound hu)
    (ApexLift.below_bound hv) (ApexLift.below_bound hw) order.ne
  let answer (j : Nat) : Bool := (j == l) && !row.rhs
  refine ⟨answer,?_ ,?_⟩
  · rw [empty]
    intro e used
    simp at used
  · intro fit
    change ([answer l,answer r] : List Bool).sum = row.rhs at fit
    have left : answer l = !row.rhs := by simp [answer]
    have right : answer r = false := by simp [answer,separate.symm]
    simp only [left,right,List.sum_cons,List.sum_nil,Bool.zero_eq_false,Bool.add_eq_xor,Bool.xor_false] at fit
    cases result : row.rhs <;> simp [result] at fit

theorem fixed_without_faces (g : Graph) (normal : PairQuotient.normalize g = g)
    (noLoop : DiamondReduction.looped g = false)
    (noTriangles : triangles g = []) (noSquares : SquareParity.squares g = []) :
    run g = some g := by
  have empty : board g = [] := by simp [board,SquareParity.system,noTriangles,noSquares]
  have ready : (survey g).1 = true := by
    apply (AffineSharedElimination.run_live (batch g)).mpr
    change XORSAT.Satisfiable (board g)
    rw [empty]
    exact ⟨fun _ => false,fun _ no => by simp at no⟩
  have nothing : select g (survey g).2 = none := by
    cases found : select g (survey g).2 with
    | none => rfl
    | some o =>
      obtain ⟨bits,valid,denied⟩ := empty_board_countermodel (selected_sound found).1 empty
      exact (denied (selected_entails found bits valid)).elim
  have fixed : advance (some g) = some g := by
    change step g = some g
    simp only [step,noLoop,ready,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,
      nothing,Option.map_none,Option.getD_none]
  simp only [run,normal,Function.iterate_fixed fixed]

end CanonicalResidual.ColourApexFold.OrientationFeedback
