import ResidualAffineDenialPhaseCoverNative
import ResidualAffineBoundedOverlapControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineDenialFusion (Query labels alphabet pool shorts_mem containsDenial_exact)
open AffineClauseVolume (Satisfiable)

def board : Equations :=
  [AffineCertificate.equation (1,2,3,false),AffineCertificate.equation (0,2,4,false)]

def guard : Literal Nat := (5,true)
def target : Row := [guard]

def core (switch : Bool) : CNF Nat :=
  (AffineClauseVolume.BoundedOverlap.Controls.residual switch).map (guard :: ·)

def extra (i : Nat) : Row := [guard,(6+i,true)]

def tails (n : Nat) : CNF Nat := (List.range n).map extra

def family (switch : Bool) (n : Nat) : Query := (board,core switch ++ tails n)

theorem family_same_support (n : Nat) :
    (family false n).2.map (List.map Prod.fst) = (family true n).2.map (List.map Prod.fst) := rfl

set_option maxHeartbeats 350000
set_option maxRecDepth 6200

private def selected (x y z : Bool) : Row :=
  if !y && !z then [guard,(1,true),(2,true)]
  else if !x && (y != z) then [guard,(0,true),(3,false)]
  else if y && (x != z) then [guard,(1,false),(4,false)]
  else [guard,(0,false),(2,false)]

private theorem selected_sound (x y z : Bool) :
    selected x y z ∈ core false ∧ ∀ a : Assignment,
      a 5 = false → a 0 = x → a 1 = y → a 2 = z → a 3 = y+z → a 4 = x+z →
      (selected x y z).eval a = false := by
  cases x <;> cases y <;> cases z <;> refine ⟨by decide, ?_⟩ <;>
    intro a hg hx hy hz h3 h4 <;>
    simp [selected,guard,Clause.eval_cons,Literal.eval,hg,hx,hy,hz,h3,h4,Bool.add_eq_xor]

private theorem solve_last_bit (x y z : Bool) (eq : x + (y+z) = false) : z = x+y := by
  cases x <;> cases y <;> cases z <;> first | rfl | contradiction

theorem base_covers : coversOn (((board,core false),target),[0,1,2]) = true := by
  rw [coversOn,Bool.and_eq_true]
  refine ⟨by decide,(List.all_eq_true (p := fun word => emptyOrCovered
    (fixed (((board,core false),target),[0,1,2].zip word),core false))).mpr ?_⟩
  intro word hw
  have count : word.length = 3 := by
    rw [ClosedComponentSqueeze.assignments_of_fits (cap := 3) (ns := [0,1,2]) (by decide),
      ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.mem_bitWords] at hw
    exact hw
  rcases word with _ | ⟨x, _ | ⟨y, _ | ⟨z,rest⟩⟩⟩ <;> simp at count
  subst rest
  apply (emptyOrCovered_exact _).mpr
  obtain ⟨there,denied⟩ := selected_sound x y z
  refine .inr ⟨_,there,fun a model => ?_⟩
  change AffineSystem.Holds ([AffineClauseLearning.pin (0,x),AffineClauseLearning.pin (1,y),
      AffineClauseLearning.pin (2,z)] ++ AffineClauseVolume.deny target ++ board) a at model
  have parts : (AffineSystem.Holds [AffineClauseLearning.pin (0,x),AffineClauseLearning.pin (1,y),
      AffineClauseLearning.pin (2,z)] a ∧ (AffineClauseVolume.deny target).Holds a) ∧ board.Holds a := by
    simpa only [fixed,AffineSystem.Holds,List.forall_mem_append] using model
  have h0 := (AffineClauseVolume.pin_holds a (0,x)).mp (parts.1.1 _ (by simp))
  have h1 := (AffineClauseVolume.pin_holds a (1,y)).mp (parts.1.1 _ (by simp))
  have h2 := (AffineClauseVolume.pin_holds a (2,z)).mp (parts.1.1 _ (by simp))
  have hg : a 5 = false := by
    have h := (AffineClauseVolume.deny_exact target a).mp parts.1.2
    simpa [target,guard,Clause.eval_cons,Literal.eval] using h
  have eq3 := parts.2 (AffineCertificate.equation (1,2,3,false)) (by simp [board])
  have eq4 := parts.2 (AffineCertificate.equation (0,2,4,false)) (by simp [board])
  have h3 : a 3 = y+z := by
    apply solve_last_bit
    simpa [AffineCertificate.equation,AffineEquation.Holds,h1,h2] using eq3
  have h4 : a 4 = x+z := by
    apply solve_last_bit
    simpa [AffineCertificate.equation,AffineEquation.Holds,h0,h2] using eq4
  exact denied a hg h0 h1 h2 h3 h4

theorem covered_append {F : Equations} {body rest : CNF Nat} {t : Row} {ns : Axis}
    (h : coversOn (((F,body),t),ns) = true) : coversOn (((F,body ++ rest),t),ns) = true := by
  obtain ⟨width,h⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨width,List.all_eq_true.mpr (fun word hw => ?_)⟩
  have localCheck := List.all_eq_true.mp h word hw
  rcases (emptyOrCovered_exact _).mp localCheck with no | ⟨c,hc,yes⟩
  · exact (emptyOrCovered_exact _).mpr (.inl no)
  · exact (emptyOrCovered_exact _).mpr (.inr ⟨c,List.mem_append_left _ hc,yes⟩)

theorem only_guarded {b : Bool} {n : Nat} {c : Row} (h : c ∈ (family b n).2) :
    ∃ r, c = guard::r := by
  rcases List.mem_append.mp h with inCore | inTails
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp inCore
    exact ⟨r,rfl⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inTails
    exact ⟨[(6+i,true)],rfl⟩

theorem no_kept (b : Bool) (n : Nat) : kept (family b n,target) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c hc against
  obtain ⟨r,rfl⟩ := only_guarded hc
  have inside : containsDenial ((family b n).1,(guard::r,target)) = true := by
    apply (containsDenial_exact _ _ _).mpr
    intro a _ no
    have h := (Bool.or_eq_false_iff.mp (by simpa only [Clause.eval_cons] using no)).1
    simp [target,Clause.eval_cons,h]
  simp [inside] at against

theorem target_in_pool (b : Bool) (n : Nat) : target ∈ pool (family b n) := by
  have appears : (5 : Nat) ∈ (family b n).2.vars := by
    apply CNF.mem_vars.mpr
    refine ⟨guard :: [(1,true),(2,true)],?_,true,by simp [guard]⟩
    change guard :: [(1,true),(2,true)] ∈ core b ++ tails n
    apply List.mem_append_left
    cases b <;> decide
  have name : (5 : Nat) ∈ labels (family b n) := by
    apply List.mem_dedup.mpr
    exact List.mem_append_right _ (CNF.mem_distinctVars.mpr appears)
  apply shorts_mem.mpr
  refine ⟨by decide,?_⟩
  intro l hl
  obtain rfl : l = guard := by simpa [target] using hl
  exact List.mem_flatMap.mpr ⟨5,name,by simp [guard]⟩

theorem room (b : Bool) (n : Nat) : 1 < (family b n).2.length := by
  simp [family,core,AffineClauseVolume.BoundedOverlap.Controls.residual]

theorem axes_present (b : Bool) (n : Nat) : [0,1,2] ∈ axes (family b n) := by
  apply axes_complete (by decide)
  intro v hv
  apply List.mem_dedup.mpr
  apply List.mem_append_left
  apply XORSAT.mem_labels.mpr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨AffineCertificate.equation (0,2,4,false),by simp [family,board],by decide⟩
  · exact ⟨AffineCertificate.equation (1,2,3,false),by simp [family,board],by decide⟩
  · exact ⟨AffineCertificate.equation (1,2,3,false),by simp [family,board],by decide⟩

theorem full_replacement (n : Nat) : ∃ c, contract (family false n) = [c] := by
  apply contract_one_of_whole (target_in_pool false n)
  have covered : discovers (family false n,target) = true := by
    exact (discovers_exact _).mpr ⟨[0,1,2],axes_present false n,covered_append base_covers⟩
  have short : (replace (family false n,target)).length < (family false n).2.length := by
    simpa [replace,no_kept] using room false n
  simp [whole,good,no_kept,short,covered]

def gapModel (v : Nat) : Bool := decide (6 ≤ v ∨ v = 0 ∨ v = 2 ∨ v = 3)

theorem gap_board : board.Holds gapModel := by
  intro e he
  simp only [board,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> decide

theorem gap_model (n : Nat) : (family true n).2.eval gapModel = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with hc | ht
  · have h : (core true).eval gapModel = true := by decide
    exact (CNF.eval_eq_true_iff ..).mp h r hc
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    have active : 6 ≤ 6+i := by omega
    simp [extra,Clause.eval_cons,Literal.eval,gapModel,active]

attribute [local irreducible] discovers coversOn

theorem gap_never_covered (n : Nat) : discovers (family true n,target) = false := by
  apply Bool.eq_false_iff.mpr
  rintro check
  obtain ⟨ns,_,ok⟩ := (discovers_exact _).mp check
  have must := coversOn_entails (q := family true n) (t := target) (ns := ns) (a := gapModel)
    ok gap_board (gap_model n)
  have actually : target.eval gapModel = false := by decide
  rw [actually] at must
  contradiction

def stressCell (s : Finset Nat) : Set Assignment :=
  { a | board.Holds a ∧ ∀ i ∈ s, (extra i).eval a = false }

def distinguish (i v : Nat) : Bool := decide (v = 6+i)

private theorem distinguish_board (i : Nat) : board.Holds (distinguish i) := by
  have h0 : 0 ≠ 6+i := by omega
  have h1 : 1 ≠ 6+i := by omega
  have h2 : 2 ≠ 6+i := by omega
  have h3 : 3 ≠ 6+i := by omega
  have h4 : 4 ≠ 6+i := by omega
  intro e he
  simp only [board,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;>
    simp [AffineCertificate.equation,AffineEquation.Holds,distinguish,h0,h1,h2,h3,h4,Bool.add_eq_xor]

private theorem distinguish_reads (i j : Nat) :
    (extra j).eval (distinguish i) = decide (j = i) := by
  have outside : 5 ≠ 6+i := by omega
  simp [extra,guard,Clause.eval_cons,Literal.eval,distinguish,outside]

theorem stressCell_injective : Function.Injective stressCell := by
  classical
  intro s t same
  have sub {s t : Finset Nat} (eq : stressCell s = stressCell t) : s ⊆ t := by
    intro i hi
    by_contra outside
    have mem : distinguish i ∈ stressCell t := by
      refine ⟨distinguish_board i,fun j hj => ?_⟩
      rw [distinguish_reads,decide_eq_false_iff_not]
      exact fun h => outside (h ▸ hj)
    have here : distinguish i ∈ stressCell s := eq.symm ▸ mem
    have bad := here.2 i hi
    simp [distinguish_reads] at bad
  exact Finset.Subset.antisymm (sub same) (sub same.symm)

theorem stressCell_nonempty (s : Finset Nat) : (stressCell s).Nonempty := by
  refine ⟨fun _ => false,?_⟩
  constructor
  · intro e he
    simp only [board,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> decide
  · intro i _
    rfl

noncomputable def stressIntersections (n : Nat) : Finset (Set Assignment) := by
  classical exact (Finset.range n).powerset.image stressCell

theorem stressCell_count (n : Nat) : (stressIntersections n).card = 2^n := by
  classical
  unfold stressIntersections
  calc
    _ = (Finset.range n).powerset.card := Finset.card_image_of_injOn stressCell_injective.injOn
    _ = _ := by rw [Finset.card_powerset,Finset.card_range]

theorem zero_board : board.Holds (fun _ => false) := by
  intro e he
  simp only [board,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> decide

theorem no_second_order (b : Bool) {n : Nat} (many : 3 ≤ n) :
    AffineClauseVolume.BoundedOverlap.solve (family b n) = none := by
  let q := family b n
  let zero : Assignment := fun _ => false
  have allTails : (tails n).filter (fun c => !c.eval zero) = tails n := by
    apply List.filter_eq_self.mpr
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    rfl
  have size : n ≤ (q.2.filter fun c => !c.eval zero).length := by
    change n ≤ ((core b ++ tails n).filter fun c => !c.eval zero).length
    rw [List.filter_append,allTails,List.length_append]
    have k : (tails n).length = n := by simp [tails]
    rw [k]
    omega
  have off : AffineClauseVolume.BoundedOverlap.shallow q = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have bound := AffineClauseVolume.BoundedOverlap.hit_bound (F := q.1) (a := zero) zero_board
      ((AffineClauseVolume.BoundedOverlap.shallow_exact q).mp h)
    omega
  have live : XORSAT.solve q.1 = true := (XORSAT.solve_eq_true_iff _).mpr ⟨zero,zero_board⟩
  simp [q] at live
  change AffineClauseVolume.BoundedOverlap.solve q = none
  simp [AffineClauseVolume.BoundedOverlap.solve,show XORSAT.solve q.1 = true from live,off]

theorem family_width (b : Bool) (n : Nat) : ∀ r ∈ (family b n).2,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with hc | ht
  · change r ∈ (AffineClauseVolume.BoundedOverlap.Controls.residual b).map (guard :: ·) at hc
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hc
    cases b <;> simp [AffineClauseVolume.BoundedOverlap.Controls.residual] at hc <;>
      rcases hc with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    simp [extra]

def allowed (v : Nat) : Bool := v == 5

theorem family_sat (b : Bool) (n : Nat) : Satisfiable (family b n) := by
  refine ⟨allowed,?_ ,?_⟩
  · change board.Holds allowed
    intro e he
    simp only [board,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> decide
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨c,rfl⟩ := only_guarded hr
    simp [guard,allowed,Clause.eval_cons,Literal.eval]

theorem full_solve (n : Nat) : solve (family false n) = some true := by
  let q := family false n
  obtain ⟨c,one⟩ := full_replacement n
  change contract q = [c] at one
  have small := contract_width q (family_width false n)
  have sat := family_sat false n
  have live : XORSAT.solve q.1 = true := (XORSAT.solve_eq_true_iff _).mpr (by
    obtain ⟨a,ha,_⟩ := sat
    exact ⟨a,ha⟩)
  have guardFits : AffineClauseVolume.fits (q.1,contract q) = true := by
    simpa [AffineClauseVolume.fits,List.all_eq_true] using small
  have sh : AffineClauseVolume.BoundedOverlap.shallow (q.1,contract q) = true := by
    apply (AffineClauseVolume.BoundedOverlap.shallow_exact _).mpr
    change AffineClauseVolume.BoundedOverlap.AtMostTwo q.1 (contract q)
    rw [one]
    simp [AffineClauseVolume.BoundedOverlap.AtMostTwo]
  have result : ∃ b, solve q = some b := by
    unfold solve AffineClauseVolume.BoundedOverlap.solve
    simp [live,guardFits,sh]
  obtain ⟨b,hb⟩ := result
  have yes := (solve_exact hb).mpr sat
  exact yes ▸ hb

theorem stressCell_realized {n : Nat} {s : Finset Nat} (h : s ⊆ Finset.range n) (b : Bool) :
    ∃ rows : Finset Row, (∀ r ∈ rows,r ∈ (family b n).2) ∧
      stressCell s = {a | board.Holds a ∧ ∀ r ∈ rows,r.eval a = false} := by
  refine ⟨s.image extra,?_,?_⟩
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp (h hi))))
  · ext a
    simp only [stressCell,Set.mem_ofPred_eq,Finset.mem_image]
    apply and_congr_right
    intro _
    constructor
    · rintro all r ⟨i,hi,rfl⟩
      exact all i hi
    · intro all i hi
      exact all _ ⟨i,hi,rfl⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Controls
