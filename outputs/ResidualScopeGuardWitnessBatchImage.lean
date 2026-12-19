import ResidualScopeGuardWitnessBatch
import ResidualScopeGuardStarTriangleFreeDetachEntry

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Detached

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open PooledUnits.TriangleFree.Padding (Gadget freshName)
open PooledUnits.TriangleFree.Encoding (Site key copy reads sites core link guard skeleton site_mem)
open PooledUnits.TriangleFree.Encoding.DetachImage (Presented port residual_origin removes_port)
open LinearEncoding (original)

set_option maxHeartbeats 1500000
local notation "detached" => SemanticSupport.ForcedFlood.Detach.normalize

structure Image (g : Gadget) (f raw : CNF Nat) (name : Nat → Nat) (k : Nat) : Prop where
  inj : Function.Injective name
  presented : Presented g f raw name
  budget : g.formula.numVars ≤ k

private def witness (name : Nat → Nat) (s : Site) : Literal Nat := (name (copy s),false)
private def source (name : Nat → Nat) (s : Site) : Literal Nat :=
  (name (original (reads s).1),(reads s).2)

private def bridge (name : Nat → Nat) (s : Site) : Clause Nat := [witness name s,source name s]

private theorem names_apart {name : Nat → Nat} (inj : Function.Injective name) (s : Site) (v : Nat) :
    name (copy s) ≠ name (original v) := by
  intro clash
  have eq := inj clash
  unfold copy original at eq
  omega

private theorem same_copy {f : CNF Nat} {name : Nat → Nat} (inj : Function.Injective name)
    {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f) (eq : name (copy s) = name (copy t)) :
    s = t := by
  have e := inj eq
  unfold copy key at e
  obtain ⟨p,sp⟩ := site_mem.mp hs
  obtain ⟨q,tq⟩ := site_mem.mp ht
  exact Prod.ext (LinearEncoding.same_index p q (by omega)) (by omega)

private theorem erase_port {g : Gadget} {name : Nat → Nat} (inj : Function.Injective name) (s : Site) :
    ((link g s).relabel name).filter (fun l => l.1 != port g name s) = bridge name s := by
  have copyApart : name (copy s) ≠ port g name s := by
    intro eq
    have impossible := inj eq
    change copy s = freshName g (key s) g.port.1 at impossible
    unfold copy freshName at impossible
    omega
  have originalApart : name (original (reads s).1) ≠ port g name s := by
    intro eq
    have impossible := inj eq
    change original (reads s).1 = freshName g (key s) g.port.1 at impossible
    unfold original freshName at impossible
    omega
  have gone : name (guard g s).1 = port g name s := rfl
  simp [link,Clause.relabel,bridge,witness,source,gone,copyApart,originalApart]

theorem row_kind {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k : Nat}
    (im : Image g f raw name k) {r : Clause Nat} (hr : r ∈ detached k raw) (nonempty : r ≠ []) :
    (∀ l ∈ r, ∃ s ∈ sites f, l = (name (copy s),true)) ∨
      (∃ s ∈ sites f, r.Perm (bridge name s)) := by
  obtain ⟨q,originalRow,observed,sub,perm⟩ := residual_origin im.inj im.presented im.budget hr nonempty
  rcases List.mem_append.mp originalRow with onCore | onLink
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp onCore
    left
    intro l hl
    have seen := perm.mem_iff.mp (sub.subset hl)
    change l ∈ [(name (copy (p,0)),true),(name (copy (p,1)),true),
      (name (copy (p,2)),true)] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with e | e | e
    · exact ⟨(p,0),site_mem.mpr ⟨hp,by change 0 < 3; decide⟩,e⟩
    · exact ⟨(p,1),site_mem.mpr ⟨hp,by change 1 < 3; decide⟩,e⟩
    · exact ⟨(p,2),site_mem.mpr ⟨hp,by change 2 < 3; decide⟩,e⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp onLink
    right
    let p := fun (l : Literal Nat) => l.1 != port g name s
    have absent := removes_port im.inj im.presented hs im.budget
    have full : r.filter p = r := by
      apply List.filter_eq_self.mpr
      intro l hl
      have v : l.1 ∈ (detached k raw).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by cases l; exact hl⟩
      exact bne_iff_ne.mpr (fun eq => absent (eq ▸ v))
    have retains : r.Sublist (observed.filter p) := full ▸ sub.filter p
    have core : (observed.filter p).Perm (bridge name s) :=
      (perm.filter p).trans (by rw [erase_port im.inj])
    have noUnit := SemanticSupport.ForcedFlood.Detach.normalize_no_unit hr
    have pos := List.length_pos_iff.mpr nonempty
    have eq : r = observed.filter p :=
      retains.eq_of_length_le (by rw [core.length_eq]; change 2 ≤ r.length; omega)
    exact ⟨s,hs,eq.symm ▸ core⟩

private theorem in_pool_copy {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k v : Nat}
    (im : Image g f raw name k) (seen : v ∈ pool (detached k raw)) :
    ∃ s ∈ sites f, v = name (copy s) := by
  obtain ⟨r,hr,good,bit⟩ := pool_iff.mp seen
  rcases row_kind im hr (List.ne_nil_of_mem bit) with head | ⟨s,_,perm⟩
  · obtain ⟨s,hs,eq⟩ := head (v,true) bit
    exact ⟨s,hs,congrArg Prod.fst eq⟩
  · have neg := perm.mem_iff.mpr (show witness name s ∈ bridge name s from List.mem_cons_self)
    have allSigns : ∀ l ∈ r, (l : Literal Nat).2 = true := List.all_eq_true.mp good
    have broken : false = true := allSigns (witness name s) neg
    exact (Bool.false_ne_true broken).elim

private theorem negative_copy_link {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k : Nat}
    (im : Image g f raw name k) {s : Site} (hs : s ∈ sites f) {r : Clause Nat} (hr : r ∈ detached k raw)
    (hit : witness name s ∈ r) : r.Perm (bridge name s) := by
  rcases row_kind im hr (List.ne_nil_of_mem hit) with pos | ⟨t,ht,perm⟩
  · obtain ⟨_,_,eq⟩ := pos (witness name s) hit
    exact (Bool.false_ne_true (congrArg Prod.snd eq)).elim
  · have mem := perm.mem_iff.mp hit
    simp only [bridge,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with care | outside
    · exact (same_copy im.inj hs ht (congrArg Prod.fst care)).symm ▸ perm
    · exact (names_apart im.inj s (reads t).1 (congrArg Prod.fst outside)).elim

private theorem binary_order {r : Clause Nat} {a b : Literal Nat} (perm : r.Perm [a,b]) :
    r = [a,b] ∨ r = [b,a] := by
  have len : r.length = 2 := perm.length_eq
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩ <;> simp at len
  have slots : x = a ∨ x = b := by
    simpa using perm.mem_iff.mp List.mem_cons_self
  rcases slots with eq | eq
  · subst x
    have left := List.Perm.cons_inv perm
    exact .inl (by simpa only [List.perm_singleton, List.cons.injEq, true_and] using left)
  · subst x
    have right := List.Perm.cons_inv (perm.trans (List.Perm.swap b a []))
    exact .inr (by simpa only [List.perm_singleton, List.cons.injEq, true_and] using right)

theorem active_copy_planned {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k v : Nat}
    (im : Image g f raw name k) (inPool : v ∈ pool (detached k raw)) :
    ∃ rule, lookup (plans (detached k raw)) v = some rule := by
  obtain ⟨s,hs,rfl⟩ := in_pool_copy im inPool
  let v := name (copy s)
  let h := detached k raw
  by_cases found : ∃ r ∈ h, (v,false) ∈ r
  · obtain ⟨r,hr,neg⟩ := found
    have eqr := negative_copy_link im hs hr neg
    have qOutside : (source name s).1 ∉ pool h := by
      intro included
      obtain ⟨t,_,eq⟩ := in_pool_copy im included
      exact names_apart im.inj t (reads s).1 eq.symm
    have suitable : suitable (pool h) h v ((v,false),source name s) = true := by
      apply suitable_iff.mpr
      refine ⟨rfl,qOutside,BinarySubstitution.valid_iff.mpr ⟨⟨?_,?_⟩,?_⟩⟩
      · exact names_apart im.inj _ _
      · apply BinarySubstitution.present_iff.mpr
        have orders : r = [(v,false),source name s] ∨ r = [source name s,(v,false)] := binary_order eqr
        rcases orders with e | e
        · exact Or.inl (e ▸ hr)
        · exact Or.inr (e ▸ hr)
      · intro q hq here
        exact (negative_copy_link im hs hq here).mem_iff.mpr
          (show source name s ∈ bridge name s by simp [bridge])
    obtain ⟨l,hl⟩ := alias_found inPool suitable
    exact ⟨some l,hl⟩
  · have pure : purePos h v = true := purePos_iff.mpr fun r hr hit => found ⟨r,hr,hit⟩
    refine ⟨none,?_⟩
    change lookup (plans h) v = some none
    have inPool' : v ∈ pool h := inPool
    simp [lookup_plans,inPool',chooseRule,pure]

private theorem alias_uses_original {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k v : Nat}
    (im : Image g f raw name k) {l : Literal Nat}
    (chosen : lookup (plans (detached k raw)) v = some (some l)) :
    ∃ s ∈ sites f, l = source name s := by
  let h := detached k raw
  have hv : v ∈ pool h := by
    by_contra off
    simp [lookup_plans,off,h] at chosen
  obtain ⟨s,hs,eq⟩ := in_pool_copy im hv
  obtain ⟨_,good⟩ := plans_valid h v _ chosen
  obtain ⟨⟨different,edge⟩,_⟩ := BinarySubstitution.valid_iff.mp good
  rcases BinarySubstitution.present_iff.mp edge with left | right
  · have rel := negative_copy_link im hs left (by simp [witness,← eq])
    have used := rel.mem_iff.mp (show l ∈ [(v,false),l] by simp)
    have ne : l ≠ witness name s := fun same => different (eq.trans (congrArg Prod.fst same).symm)
    exact ⟨s,hs,(show l = witness name s ∨ l = source name s by simpa [bridge] using used).resolve_left ne⟩
  · have rel := negative_copy_link im hs right (by simp [witness,← eq])
    have used := rel.mem_iff.mp (show l ∈ [l,(v,false)] by simp)
    have ne : l ≠ witness name s := fun same => different (eq.trans (congrArg Prod.fst same).symm)
    exact ⟨s,hs,(show l = witness name s ∨ l = source name s by simpa [bridge] using used).resolve_left ne⟩

private theorem positive_copy_gets_plan {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k : Nat}
    (im : Image g f raw name k) (s : Site) {r : Clause Nat} (hr : r ∈ detached k raw)
    (hit : (name (copy s),true) ∈ r) :
    ∃ rule, lookup (plans (detached k raw)) (name (copy s)) = some rule := by
  rcases row_kind im hr (List.ne_nil_of_mem hit) with left | ⟨t,ht,perm⟩
  · have pos : positive r = true := List.all_eq_true.mpr fun l hl => by
      obtain ⟨_,_,rfl⟩ := left l hl
      rfl
    exact active_copy_planned im (pool_iff.mpr ⟨r,hr,pos,hit⟩)
  · have impossible := perm.mem_iff.mp hit
    simp only [bridge,List.mem_cons,List.not_mem_nil,or_false] at impossible
    rcases impossible with one | two
    · exact (Bool.false_ne_true (congrArg Prod.snd one).symm).elim
    · exact (names_apart im.inj s (reads t).1 (congrArg Prod.fst two)).elim

private theorem no_positive_copy {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k : Nat}
    (im : Image g f raw name k) (s : Site) {r : Clause Nat} (hr : r ∈ contract (detached k raw)) :
    (name (copy s),true) ∉ r := by
  intro hit
  rcases contract_lit_origin hr hit with ⟨okay,q,hq,seen⟩ | ⟨_,chosen⟩
  · obtain ⟨rule,planned⟩ := positive_copy_gets_plan im s hq seen
    rw [planned] at okay
    contradiction
  · obtain ⟨t,_,eq⟩ := alias_uses_original im chosen
    exact names_apart im.inj s (reads t).1 (congrArg Prod.fst eq)

def retract (k : Nat) (f : CNF Nat) : CNF Nat := cleanup (detached k f)

theorem retract_no_witness {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k : Nat}
    (im : Image g f raw name k) (s : Site) : name (copy s) ∉ (retract k raw).vars := by
  intro active
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp active
  obtain ⟨inside,kept⟩ := List.mem_filter.mp hr
  cases b
  · have readback := List.all_eq_true.mp kept (name (copy s),false) hl
    obtain ⟨q,hq,positive⟩ := (PureSweep.occurs_iff ..).mp readback
    exact no_positive_copy im s hq positive
  · exact no_positive_copy im s inside hl

theorem retract_original_names {g : Gadget} {f raw : CNF Nat} {name : Nat → Nat} {k : Nat}
    (im : Image g f raw name k) (width : ∀ r ∈ f, r.length = 3) {v : Nat}
    (seen : v ∈ (retract k raw).vars) :
    ∃ u ∈ f.vars, v = name (original u) := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp seen
  have fromContract := (List.mem_filter.mp hr).1
  have sourceName (s : Site) (hs : s ∈ sites f) (eq : (v,b) = source name s) :
      ∃ u ∈ f.vars, v = name (original u) := by
    have listed := (site_mem.mp hs).1
    have row := List.fst_mem_of_mem_zipIdx listed
    have slot := (site_mem.mp hs).2
    refine ⟨(reads s).1,?_,congrArg Prod.fst eq⟩
    have len : s.2 < s.1.1.length := by
      have checked : (s.1.1 : Clause Nat).length = 3 := width _ row
      omega
    have lit : reads s ∈ s.1.1 := by
      obtain ⟨p,j⟩ := s
      rw [PooledUnits.TriangleFree.Encoding.reads_get len]
      exact List.getElem_mem len
    exact CNF.mem_vars.mpr ⟨s.1.1,row,(reads s).2,by simpa only [Prod.eta] using lit⟩
  rcases contract_lit_origin fromContract hl with ⟨_,q,hq,here⟩ | ⟨_,chosen⟩
  · rcases row_kind im hq (List.ne_nil_of_mem here) with core | ⟨s,hs,perm⟩
    · obtain ⟨s,_,eq⟩ := core _ here
      have clash : v = name (copy s) := congrArg Prod.fst eq
      exact (retract_no_witness im s (clash ▸ seen)).elim
    · have parts := perm.mem_iff.mp here
      simp only [bridge,List.mem_cons,List.not_mem_nil,or_false] at parts
      rcases parts with one | out
      · have clash : v = name (copy s) := congrArg Prod.fst one
        exact (retract_no_witness im s (clash ▸ seen)).elim
      · exact sourceName s hs out
  · obtain ⟨s,hs,out⟩ := alias_uses_original im chosen
    exact sourceName s hs out

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Detached
