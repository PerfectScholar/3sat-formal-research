import ResidualScopeGuardStarTriangleFreeExact
import ResidualAffineEmptyThreeEncodingWidth
import ResidualTrailRestriction

/-! A width-bounded refutation of the triangle-free padding projects to
the source without increasing width. All private pad variables are
identified with signs of one fresh unit, then that unit is restricted. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding

open Cslib.Logic.PL
open Padding (Gadget freshName pad)
open LinearEncoding (Indexed original)
open CanonicalResidual.AffineEmptyThreeEncoding (transfer_refutation)

private abbrev renameLiteral := CanonicalResidual.AffineEmptyThreeEncoding.rename
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width (Taut)
open UnitCutWidth (Bounded Covered)

set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

private noncomputable def model (g : Gadget) : Nat → Bool := Classical.choose g.live

private noncomputable def projectName (g : Gadget) (f : CNF Nat) (u n : Nat) : Literal Nat :=
  if n % 2 = 0 then (n/2,true)
  else if n % 4 = 1 then
    let k := n/4
    reads ((f.getD (k/3) [],k/3),k%3)
  else (u,model g ((n/4)%g.bound))

private theorem projectName_original (g : Gadget) (f : CNF Nat) (u v : Nat) :
    projectName g f u (original v) = (v,true) := by
  have even : original v % 2 = 0 := by unfold original; omega
  have half : original v / 2 = v := by unfold original; omega
  simp [projectName,even,half]

private theorem projectName_copy {f : CNF Nat} {s : Site} (hs : s ∈ sites f) (g : Gadget) (u : Nat) :
    projectName g f u (copy s) = reads s := by
  obtain ⟨atRow,atSlot⟩ := site_mem.mp hs
  have odd : copy s % 2 ≠ 0 := by unfold copy; omega
  have tag : copy s % 4 = 1 := by unfold copy; omega
  have keyEq : copy s / 4 = key s := by unfold copy; omega
  have rowEq : key s / 3 = s.1.2 := by unfold key; omega
  have slotEq : key s % 3 = s.2 := by unfold key; omega
  have fetch : f.getD s.1.2 [] = s.1.1 := by
    rw [List.getD_eq_getElem?_getD,List.mem_zipIdx_iff_getElem?.mp atRow]; rfl
  simp only [projectName,odd,ite_false,tag,ite_true,keyEq,rowEq,slotEq,fetch]

private theorem projectName_pad (g : Gadget) (f : CNF Nat) (u k : Nat) {v : Nat} (small : v < g.bound) :
    projectName g f u (freshName g k v) = (u,model g v) := by
  have odd : freshName g k v % 2 ≠ 0 := by unfold freshName; omega
  have tag : freshName g k v % 4 ≠ 1 := by simp [Padding.newName_tag]
  simp [projectName,odd,tag,(Padding.freshName_decode g k small).2]

private theorem mapped_core {f : CNF Nat} (shape : ∀ r ∈ f,r.length = 3) {p : Indexed}
    (hp : p ∈ f.zipIdx) (g : Gadget) (u : Nat) : (core p).map (renameLiteral (projectName g f u)) = p.1 := by
  have h0 : (p,0) ∈ sites f := site_mem.mpr ⟨hp,by simp⟩
  have h1 : (p,1) ∈ sites f := site_mem.mpr ⟨hp,by simp⟩
  have h2 : (p,2) ∈ sites f := site_mem.mpr ⟨hp,by simp⟩
  have size := shape _ (List.fst_mem_of_mem_zipIdx hp)
  have s0 : 0 < p.1.length := by omega
  have s1 : 1 < p.1.length := by omega
  have s2 : 2 < p.1.length := by omega
  have same : [p.1[0],p.1[1],p.1[2]] = p.1 := by
    obtain ⟨r,i⟩ := p
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> simp_all
  simpa [core,renameLiteral,CanonicalResidual.AffineEmptyThreeEncoding.rename,projectName_copy h0,projectName_copy h1,projectName_copy h2,
    reads_get s0,reads_get s1,reads_get s2] using same

private theorem mapped_link {f : CNF Nat} {s : Site} (hs : s ∈ sites f) (g : Gadget) (u : Nat) :
    Taut ((link g s).map (renameLiteral (projectName g f u))) := by
  refine ⟨(reads s).1,?_,?_⟩
  all_goals cases h : (reads s).2 <;> simp [link,renameLiteral,CanonicalResidual.AffineEmptyThreeEncoding.rename,projectName_copy hs,projectName_original,h]

private theorem mapped_pad {f : CNF Nat} (g : Gadget) (u k : Nat) {r : Clause Nat}
    (hr : r ∈ pad g k) : (u,true) ∈ r.map (renameLiteral (projectName g f u)) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have good : g.formula.eval (model g) = true := Classical.choose_spec g.live
  obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp good c hc)
  have used : l.1 ∈ g.formula.vars := CNF.mem_vars.mpr ⟨c,hc,l.2,by simpa using hl⟩
  refine List.mem_map.mpr ⟨(freshName g k l.1,l.2), List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
  cases bit : l.2 <;> simp [renameLiteral,CanonicalResidual.AffineEmptyThreeEncoding.rename,projectName_pad g f u k (g.range _ used),bit,truth]

private theorem without_unit {f : CNF Nat} {u w : Nat} (fresh : u ∉ f.vars)
    (proof : (f ++ [[(u,true)]]).RefutableInWidth w) : f.RefutableInWidth w := by
  obtain ⟨ls,valid,empty,width⟩ := proof
  obtain ⟨ts,rest,_,sub,count⟩ := valid.restrict u true
  have eq : (f ++ [[(u,true)]]).restrict u true = f := by
    rw [TrailRestriction.restrict_append,CNF.restrict_eq_self_of_notMem_vars fresh]
    simp [CNF.restrict]
  obtain ⟨r,listed,inNil⟩ := sub [] empty (by simp)
  have nil : r = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ hr => List.not_mem_nil (inNil _ hr)
  have zero : ts.countP (fun c => w < c.width) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (count w).trans
    exact Nat.le_of_eq (List.countP_eq_zero.mpr (by
      intro c hc
      simp [Nat.not_lt_of_ge (width c hc)]))
  refine ⟨ts,eq ▸ rest,nil ▸ listed,?_⟩
  intro c hc
  have notWide := List.countP_eq_zero.mp zero c hc
  simpa using notWide

theorem encode_width_back {f : CNF Nat} {w : Nat} (three : 3 ≤ w) (shape : ∀ r ∈ f,r.length = 3)
    (g : Gadget) (proof : (encode g f).RefutableInWidth w) : f.RefutableInWidth w := by
  let u := f.vars.toFinset.sup id + 1
  have fresh : u ∉ f.vars := by
    intro hit
    have h : u ≤ f.vars.toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hit)
    unfold u at h
    omega
  apply without_unit fresh
  apply transfer_refutation (projectName g f u) _ proof
  intro r hr _
  rcases List.mem_append.mp hr with skeletonRow | padRow
  · rcases List.mem_append.mp skeletonRow with fromCore | fromLink
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp fromCore
      rw [mapped_core shape hp]
      have source := List.fst_mem_of_mem_zipIdx hp
      exact .inr ⟨p.1,.input (List.mem_append_left _ source)
        ((List.toFinset_card_le _).trans ((shape _ source).le.trans three)),fun _ => id⟩
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp fromLink
      exact .inl (mapped_link hs g u)
  · obtain ⟨s,_,used⟩ := List.mem_flatMap.mp padRow
    exact .inr ⟨[(u,true)],.input (List.mem_append_right _ (by simp)) (by simp [Clause.width]; omega),
      fun l hl => (List.mem_singleton.mp hl).symm ▸ mapped_pad g u (key s) used⟩

#print axioms encode_width_back

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
