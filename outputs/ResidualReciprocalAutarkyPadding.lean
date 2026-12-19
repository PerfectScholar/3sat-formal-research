import ResidualReciprocalAutarkyNative
import ResidualThreeGuardMatchingBudgetHardness
import ResidualBinaryTorsoCenterContraction

namespace CanonicalResidual.ReciprocalAutarky.PaddingRecovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic
open AutarkyWidth (Autarky)
open Padding (pad floor home spare left right wire wires anchors)
open BinaryTorsoPath.TwoCut

set_option maxHeartbeats 760000

private theorem pair_ne (i : Nat) : left i ≠ right i := by unfold left right; omega

theorem wire_autarky {k i : Nat} (f : CNF Nat) (inside : i < k+1) :
    Autarky (pad k f) ([left i,right i] : List Nat).toFinset (pairValue (left i,true) (right i,false)) := by
  intro r used ⟨l,here,touched⟩
  have who : l.1 = left i ∨ l.1 = right i := by simpa using touched
  obtain ⟨nearL,nearR⟩ := Padding.hub_small inside
  rcases Padding.row_view used with original | ⟨j,hj,x,hx,b,rfl⟩
  · have far := Padding.anchor_far (Padding.body_name original here)
    omega
  · have kind := (Padding.wire_names here).2
    have hxFar := Padding.anchor_far hx
    have eq : j = i := by
      rcases who with same | same <;> rcases kind with name | name | name <;>
        unfold left right at * <;> omega
    subst j
    cases b
    · exact ⟨(right i,false),by simp [wire],by simp,by simp [pairValue,Ne.symm (pair_ne i)]⟩
    · exact ⟨(left i,true),by simp [wire],by simp,by simp [pairValue]⟩

private theorem hub_domains {k i : Nat} (f : CNF Nat) (hi : i < k+1) :
    left i ∈ domain (pad k f) ∧ right i ∈ domain (pad k f) := by
  let source := pad k f
  let l : Literal Nat := (left i,true)
  let q : Literal Nat := (right i,false)
  have different : l.1 ≠ q.1 := pair_ne i
  have directions := (pair_exact different).mp (wire_autarky f hi)
  have used (b : Bool) : wire i (spare k 0) b ∈ source :=
    Padding.wire_mem hi (Padding.spare_anchor f (Nat.zero_lt_succ _)) b
  have leftLive : l.1 ∈ source.vars := CNF.mem_vars.mpr ⟨_,used true,true,by simp [l,wire]⟩
  have rightLive : q.1 ∈ source.vars := CNF.mem_vars.mpr ⟨_,used false,false,by simp [q,wire]⟩
  exact ⟨mem_domain.mpr ⟨l,rfl,(marked_exact source l).mpr
      ⟨leftLive,Or.inr ⟨q,rightLive,Ne.symm different,directions.1,directions.2⟩⟩⟩,
    mem_domain.mpr ⟨q,rfl,(marked_exact source q).mpr
      ⟨rightLive,Or.inr ⟨l,leftLive,different,directions.2,directions.1⟩⟩⟩⟩

private theorem anchors_outside {k : Nat} (hk : 1 ≤ k) {f : CNF Nat} {x : Nat} (hx : x ∈ anchors k f) :
    x ∉ domain (pad k f) := by
  intro active
  obtain ⟨ds,value,hxDs,_,small,safe⟩ := domain_certificate active
  have demand (i : Nat) (inside : i < k+1) : ∃ v ∈ ds.toFinset,v = left i ∨ v = right i := by
    let b := !(value x)
    have row := Padding.wire_mem inside hx b
    obtain ⟨l,used,name,good⟩ := safe _ row
      ⟨(x,b),List.mem_cons_self,List.mem_toFinset.mpr hxDs⟩
    obtain ⟨bit,atName⟩ := Padding.wire_names used
    have off : l.1 ≠ x := by
      intro same
      have conflict : value x = !(value x) := by rw [same,bit] at good; exact good
      cases c : value x <;> simp [c] at conflict
    exact ⟨l.1,name,atName.resolve_left off⟩
  obtain ⟨v,hv,pickV⟩ := demand 0 (by omega)
  obtain ⟨w,hw,pickW⟩ := demand 1 (by omega)
  have far := Padding.anchor_far hx
  have xV : x ≠ v := by
    rcases pickV with rfl | rfl <;> unfold left right floor at * <;> omega
  have xW : x ≠ w := by
    rcases pickW with rfl | rfl <;> unfold left right floor at * <;> omega
  have dvw : v ≠ w := by
    rcases pickV with rfl | rfl <;> rcases pickW with rfl | rfl <;> unfold left right at * <;> omega
  have incl : ({x,v,w} : Finset Nat) ⊆ ds.toFinset := by
    intro n found
    simp only [Finset.mem_insert,Finset.mem_singleton] at found
    rcases found with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr hxDs
    · exact hv
    · exact hw
  have total := Finset.card_le_card incl
  have new : x ∉ ({v,w} : Finset Nat) := by simp [xV,xW]
  rw [Finset.card_insert_of_notMem new,Finset.card_pair dvw] at total
  have upper := List.toFinset_card_le ds
  omega

theorem padding_domain {k : Nat} (hk : 1 ≤ k) (f : CNF Nat) (v : Nat) :
    v ∈ domain (pad k f) ↔ ∃ i < k+1,v = left i ∨ v = right i := by
  constructor
  · intro h
    obtain ⟨r,used,b,literal⟩ := CNF.mem_vars.mp (domain_live h)
    exact (Padding.every_name used literal).resolve_left (fun ha => anchors_outside hk ha h)
  · rintro ⟨i,hi,eq | eq⟩
    · exact eq.symm ▸ (hub_domains f hi).1
    · exact eq.symm ▸ (hub_domains f hi).2

theorem erase_padding {k : Nat} (hk : 1 ≤ k) (f : CNF Nat) :
    step (pad k f) = f.relabel (home k) := by
  change ((f.relabel (home k) ++ wires k f).filter
      (fun r => !(UniformAutarky.touches (domain (pad k f)) r))) = f.relabel (home k)
  rw [List.filter_append]
  have retained : ((f.relabel (home k)).filter
      (fun r => !(UniformAutarky.touches (domain (pad k f)) r))) = f.relabel (home k) := by
    apply List.filter_eq_self.mpr
    intro r h
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro touched
    obtain ⟨l,used,hv⟩ := (UniformAutarky.touches_iff ..).mp touched
    exact anchors_outside hk (Padding.body_name h used) (List.mem_toFinset.mp hv)
  have removed : ((wires k f).filter (fun r => !(UniformAutarky.touches (domain (pad k f)) r))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    obtain ⟨i,hi,seen⟩ := List.mem_flatMap.mp used
    obtain ⟨x,hx,row⟩ := List.mem_flatMap.mp seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    have every (b : Bool) : UniformAutarky.touches (domain (pad k f)) (wire i x b) = true :=
      (UniformAutarky.touches_iff ..).mpr ⟨(left i,b),by simp [wire],
        List.mem_toFinset.mpr (hub_domains f (List.mem_range.mp hi)).1⟩
    rcases row with rfl | rfl <;> simp [every]
  rw [retained,removed,List.append_nil]

def solve (f : CNF Nat) : Option Bool := Automatic.solve (step f)

theorem solve_exact {f : CNF Nat} {answer : Bool} (h : solve f = some answer) :
    answer = true ↔ f.Satisfiable := (Automatic.solve_exact h).trans (step_sat f)

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) :=
  Automatic.solve_poly.comp step_poly

def pairedControl (flip : Bool) : CNF Nat :=
  [[(2,true),(0,!flip),(1,true)],[(2,false),(0,false),(1,false)],
    [(3,true),(0,true),(1,true)],[(3,false),(0,false),(1,false)]]

theorem control_same_support : (pairedControl false).map (List.map Prod.fst) =
    (pairedControl true).map (List.map Prod.fst) := rfl

theorem control_opposite_scan :
    CenterContraction.strip (pairedControl false,(0,1)) = some [] ∧
    CenterContraction.strip (pairedControl true,(0,1)) = none ∧
    step (pairedControl true) = [] := by decide +kernel

theorem control_one_direction :
    Autarky (pairedControl true) ([0,1] : List Nat).toFinset (pairValue (0,false) (1,true)) ∧
    ¬ Autarky (pairedControl true) ([0,1] : List Nat).toFinset (pairValue (0,true) (1,false)) := by
  constructor
  · apply (pair_exact (f := pairedControl true) (l := (0,false)) (q := (1,true)) (by decide)).mpr
    have first : supports (pairedControl true) (0,false) = some [(3,true),(1,true)] := by decide +kernel
    have second : supports (pairedControl true) (1,true) = some [(0,false)] := by decide +kernel
    exact ⟨((supports_mem (q := (1,true)) first).mp (by simp)).2,
      ((supports_mem (q := (0,false)) second).mp (by simp)).2⟩
  · intro yes
    obtain ⟨needs,_⟩ :=
      (pair_exact (f := pairedControl true) (l := (0,true)) (q := (1,false)) (by decide)).mp yes
    have exampleRow : [(2,true),(0,false),(1,true)] ∈ bad (pairedControl true) (0,true) := by decide +kernel
    have rejected : ((1,false) : Literal Nat) ∉ [(2,true),(0,false),(1,true)] := by decide
    exact rejected (needs _ exampleRow)

end CanonicalResidual.ReciprocalAutarky.PaddingRecovery
