import ResidualSemanticPivotMonochromaticHard
import ResidualSemanticSupportNeutralFloodNative
import ResidualPortedLinearOnePort

/-! The neutral one-port scan exactly strips the monochromatic padding at capacity eight. -/
namespace CanonicalResidual.MonochromaticLinearPadding.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Finset DistinctSupports TwoTerminal SemanticSupport
open DenseLinearPadding (home localName)
open PortedLinearPadding.OnePort (Linked)

set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

private theorem table_name {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat} (hl : l ∈ r) :
    l.1 < 9 := by
  have check : table.all (fun q => q.all (fun p => decide (p.1 < 9))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check r hr) l hl)

private theorem table_private {r : Clause Nat} (hr : r ∈ table) :
    ∃ l ∈ r, l.1 ≠ 0 := by
  have check : table.all (fun q => q.any (fun l => l.1 != 0)) = true := by decide +kernel
  obtain ⟨l,hl,off⟩ := List.any_eq_true.mp (List.all_eq_true.mp check r hr)
  exact ⟨l,hl,bne_iff_ne.mp off⟩

private theorem adjacent {j k : Nat} (hj : j < 9) (hk : k < 9) : Linked table j k := by
  let has (r : Clause Nat) (x : Nat) := r.any (fun l => l.1 == x)
  have check : (List.range 9).all (fun x => (List.range 9).all (fun y =>
      table.any (fun r => has r x && has r y))) = true := by decide +kernel
  obtain ⟨r,hr,seen⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk))
  simp only [Bool.and_eq_true] at seen
  obtain ⟨first,firstMem,eqFirst⟩ := List.any_eq_true.mp seen.1
  obtain ⟨second,secondMem,eqSecond⟩ := List.any_eq_true.mp seen.2
  obtain ⟨a,b⟩ := first
  obtain ⟨c,d⟩ := second
  have firstName : a = j := beq_iff_eq.mp eqFirst
  have secondName : c = k := beq_iff_eq.mp eqSecond
  exact ⟨r,hr,b,d,firstName ▸ firstMem,secondName ▸ secondMem⟩

private theorem home_local (v : Nat) : home v = localName v 0 := by simp [localName]

private theorem address_eq {v w j k : Nat} (hj : j < 9) (hk : k < 9)
    (eq : localName v j = localName w k) : v = w ∧ j = k :=
  PortedLinearPadding.address_eq (stride := 16) (by decide) (by omega) (by omega) eq

private theorem occurs {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem row_at {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) {r : Clause Nat}
    (hr : r ∈ table) : r.relabel (localName v) ∈ pad f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hr⟩)

private theorem home_row {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) :
    r.relabel home ∈ pad f := List.mem_append_left _ (List.mem_map_of_mem hr)

private theorem origins {f : CNF Nat} {x : Nat} (hx : x ∈ (pad f).vars) :
    ∃ v ∈ f.distinctVars, ∃ k < 9, x = localName v k := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hx
  rcases List.mem_append.mp hr with old | extra
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp old
    obtain ⟨l,used,eq⟩ := List.mem_map.mp hl
    exact ⟨l.1,CNF.mem_distinctVars.mpr (occurs hq used),0,by decide,
      (congrArg Prod.fst eq).symm.trans (home_local _)⟩
  · obtain ⟨v,hv,added⟩ := List.mem_flatMap.mp extra
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp added
    obtain ⟨l,used,eq⟩ := List.mem_map.mp hl
    exact ⟨v,hv,l.1,table_name hq used,(congrArg Prod.fst eq).symm⟩

private theorem private_owner {f : CNF Nat} {r : Clause Nat} (hr : r ∈ pad f)
    {v k : Nat} (small : k < 9) (off : k ≠ 0) {b : Bool} (hit : (localName v k,b) ∈ r) :
    ∃ q ∈ table, r = q.relabel (localName v) := by
  rcases List.mem_append.mp hr with old | extra
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp old
    obtain ⟨l,_,eq⟩ := List.mem_map.mp hit
    have same : localName l.1 0 = localName v k :=
      (home_local _).symm.trans (congrArg Prod.fst eq)
    exact (off (address_eq (by decide) small same).2.symm).elim
  · obtain ⟨w,_,added⟩ := List.mem_flatMap.mp extra
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp added
    obtain ⟨l,used,eq⟩ := List.mem_map.mp hit
    have same : localName w l.1 = localName v k := congrArg Prod.fst eq
    obtain rfl := (address_eq (table_name hq used) small same).1
    exact ⟨q,hq,rfl⟩

private def vertices (v : Nat) : Finset Nat := (Finset.range 9).image (localName v)

private theorem in_vertices {v x : Nat} :
    x ∈ vertices v ↔ ∃ k < 9, localName v k = x := by
  simp [vertices]

private theorem vertices_card (v : Nat) : (vertices v).card = 9 := by
  have inj : Function.Injective (localName v) := fun _ _ h => Nat.add_left_cancel h
  simp [vertices,Finset.card_image_of_injective _ inj]

private theorem disjoint_vertices {v w x : Nat} (different : v ≠ w)
    (hv : x ∈ vertices v) (hw : x ∈ vertices w) : False := by
  obtain ⟨j,hj,rfl⟩ := in_vertices.mp hv
  obtain ⟨k,hk,eq⟩ := in_vertices.mp hw
  exact different (address_eq hj hk eq.symm).1

private theorem vars_dedup {f : CNF Nat} {v : Nat} : v ∈ CNF.vars (f.dedup) ↔ v ∈ f.vars := by
  simp only [CNF.mem_vars,List.mem_dedup]

private theorem follows {f : CNF Nat} {border : Nat} {inside : Names}
    (closed : Closed f (border,border) inside) {v w : Nat} (edge : Linked f v w)
    (hit : v ∈ inside) (off : w ≠ border) : w ∈ inside := by
  obtain ⟨r,hr,b,c,first,second⟩ := edge
  have touched : r ∈ localRows f inside := mem_local.mpr ⟨hr,(v,b),first,hit⟩
  exact (closed r touched (w,c) second).resolve_right (fun nope => nope.elim off off)

private theorem surviving_vertices {f : CNF Nat} {border v j : Nat} {inside : Names}
    (closed : Closed (pad f).dedup (border,border) inside) (hv : v ∈ f.distinctVars)
    (hj : j < 9) (hit : localName v j ∈ inside) :
    (vertices v).erase border ⊆ inside.toFinset := by
  intro w hw
  obtain ⟨off,known⟩ := Finset.mem_erase.mp hw
  obtain ⟨k,hk,rfl⟩ := in_vertices.mp known
  obtain ⟨r,hr,b,c,first,second⟩ := adjacent hj hk
  exact List.mem_toFinset.mpr (follows closed
    ⟨_,List.mem_dedup.mpr (row_at hv hr),b,c,List.mem_map_of_mem first,List.mem_map_of_mem second⟩ hit off)

private theorem fits_at_removed {k : Nat} {f : CNF Nat} {x : Nat}
    (hx : x ∈ NeutralFlood.removed k f) :
    ∃ port inside, NeutralFlood.Fits k f port inside ∧ x ∈ inside ∧ x ∈ f.vars := by
  obtain ⟨out,planned,used⟩ := List.mem_flatten.mp hx
  obtain ⟨⟨port,seed⟩,pair,rfl⟩ := List.mem_map.mp planned
  obtain ⟨_,_,entry⟩ := List.mem_flatMap.mp pair
  obtain ⟨_,active,eq⟩ := List.mem_map.mp entry
  have seedLive : seed ∈ f.distinctVars := by
    have same : _ = seed := congrArg Prod.snd eq
    exact same ▸ active
  let inside := flood k f (port,port) seed
  change x ∈ (if NeutralFlood.passes k f port inside then inside else []) at used
  split at used
  next passed =>
    have fit := ((NeutralFlood.passes_iff ..).mp passed).1
    have all : inside ⊆ f.distinctVars := by
      cases k with
      | zero => simpa [inside,flood] using seedLive
      | succ n => simpa only [inside,flood,Function.iterate_succ_apply'] using
          (grow_active f (port,port) ((grow f (port,port))^[n] [seed]))
    exact ⟨port,inside,fit,used,CNF.mem_distinctVars.mp (all used)⟩
  next => exact (List.not_mem_nil used).elim

/-- Even one deleted name forces at least eight names into a fitted region. -/
theorem fixed_below_eight (f : CNF Nat) {k : Nat} (small : k < 8) :
    NeutralFlood.prepare k (pad f).dedup = (pad f).dedup := by
  have none : NeutralFlood.removed k (pad f).dedup = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x deleted
    obtain ⟨port,inside,fit,hit,live⟩ := fits_at_removed deleted
    obtain ⟨v,hv,j,hj,rfl⟩ := origins (vars_dedup.mp live)
    have enough : 8 ≤ ((vertices v).erase port).card := by
      by_cases covered : port ∈ vertices v
      · simp [Finset.card_erase_of_mem covered,vertices_card]
      · simp [Finset.erase_eq_of_notMem covered,vertices_card]
    exact (not_le_of_gt small) (enough.trans ((Finset.card_le_card
      (surviving_vertices fit.2.2.2 hv hj hit)).trans ((List.toFinset_card_le _).trans fit.2.2.1)))
  simp [NeutralFlood.prepare,none,outsideRows,touches]

private def privateNames (v : Nat) : Names := (List.range 8).map (fun j => localName v (j+1))

private theorem in_private {v x : Nat} :
    x ∈ privateNames v ↔ ∃ k < 9, k ≠ 0 ∧ localName v k = x := by
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have small := List.mem_range.mp hj
    exact ⟨j+1,by omega,by omega,rfl⟩
  · rintro ⟨k,hk,off,rfl⟩
    exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by rw [show k-1+1 = k by omega]⟩

private theorem port_out (v : Nat) : localName v 0 ∉ privateNames v := by
  intro h
  obtain ⟨k,small,nz,eq⟩ := in_private.mp h
  exact nz (address_eq small (by decide) eq).2

private theorem private_rows {f : CNF Nat} {v : Nat} {r : Clause Nat}
    (hr : r ∈ localRows (pad f).dedup (privateNames v)) :
    ∃ q ∈ table, r = q.relabel (localName v) := by
  obtain ⟨listed,⟨x,b⟩,literal,hit⟩ := mem_local.mp hr
  obtain ⟨k,small,off,rfl⟩ := in_private.mp hit
  exact private_owner (List.mem_dedup.mp listed) small off literal

private theorem private_closed (f : CNF Nat) (v : Nat) :
    Closed (pad f).dedup (localName v 0,localName v 0) (privateNames v) := by
  intro r hr l hl
  obtain ⟨q,hq,rfl⟩ := private_rows hr
  obtain ⟨⟨k,b⟩,used,rfl⟩ := List.mem_map.mp hl
  by_cases zero : k = 0
  · exact Or.inr (Or.inl (by subst k; rfl))
  · exact Or.inl (in_private.mpr ⟨k,table_name hq used,zero,rfl⟩)

private theorem private_neutral (f : CNF Nat) (v : Nat) :
    NeutralFlood.Neutral (pad f).dedup (privateNames v) := by
  intro a
  let w (x : Nat) := if x ∈ privateNames v then fill (a (localName v 0)) (x % 16) else a x
  refine ⟨w,fun x off => by simp [w,off],?_⟩
  have agree (k : Nat) (hk : k ∈ table.vars) :
      (w ∘ localName v) k = fill (a (localName v 0)) k := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hk
    have small := table_name hr hl
    by_cases zero : k = 0
    · subst k
      simp [w,port_out,fill_home]
    · have chosen : localName v k ∈ privateNames v := in_private.mpr ⟨k,small,zero,rfl⟩
      have rem : localName v k % 16 = k :=
        (PortedLinearPadding.decode (stride := 16) (by decide) v (by omega)).2
      simp [w,chosen,rem]
  have solved := (CNF.eval_congr agree).trans (fill_eval (a (localName v 0)))
  refine (CNF.eval_eq_true_iff ..).mpr fun r hr => ?_
  obtain ⟨q,hq,rfl⟩ := private_rows hr
  rw [Clause.eval_relabel]
  exact (CNF.eval_eq_true_iff ..).mp solved q hq

theorem private_removed {f : CNF Nat} {v k : Nat} (hv : v ∈ f.distinctVars) (hk : k < 9) (off : k ≠ 0) :
    localName v k ∈ NeutralFlood.removed 8 (pad f).dedup := by
  have active (j : Nat) (small : j < 9) : localName v j ∈ CNF.distinctVars ((pad f).dedup) := by
    obtain ⟨r,hr,b,_,lit,_⟩ := adjacent small (show 0 < 9 by decide)
    exact CNF.mem_distinctVars.mpr (vars_dedup.mpr
      (CNF.mem_vars.mpr ⟨_,row_at hv hr,b,List.mem_map_of_mem lit⟩))
  have hit : localName v k ∈ privateNames v := in_private.mpr ⟨k,hk,off,rfl⟩
  exact NeutralFlood.removed_contains (active 0 (by decide))
    (fun _ h => by obtain ⟨j,hj,_,rfl⟩ := in_private.mp h; exact active j hj)
    ⟨List.ne_nil_of_mem hit,port_out v,by simp [privateNames],private_closed f v⟩ (private_neutral f v) hit

private theorem source_link {f : CNF Nat}
    (wide : ∀ r ∈ f, 2 ≤ (support r).card) {v : Nat} (hv : v ∈ f.vars) :
    ∃ w, w ≠ v ∧ Linked (pad f).dedup (localName v 0) (localName w 0) ∧ w ∈ f.distinctVars := by
  obtain ⟨r,hr,b,first⟩ := CNF.mem_vars.mp hv
  have not_single : ¬ support r ⊆ ({v} : Finset Nat) := by
    intro sub
    have small := Finset.card_le_card sub
    simp only [Finset.card_singleton] at small
    have big := wide r hr
    omega
  obtain ⟨w,hw,different⟩ := Finset.not_subset.mp not_single
  obtain ⟨⟨x,c⟩,second,rfl⟩ := support_mem.mp hw
  have secondLive : x ∈ f.distinctVars := CNF.mem_distinctVars.mpr (occurs hr second)
  refine ⟨x,by simpa using different,?_,secondLive⟩
  rw [← home_local,← home_local]
  exact ⟨_,List.mem_dedup.mpr (home_row hr),b,c,List.mem_map_of_mem first,List.mem_map_of_mem second⟩

theorem home_kept {f : CNF Nat} (wide : ∀ r ∈ f, 2 ≤ (support r).card)
    {v : Nat} (hv : v ∈ f.vars) : home v ∉ NeutralFlood.removed 8 (pad f).dedup := by
  rw [home_local]
  intro removed
  obtain ⟨port,inside,fit,hit,_⟩ := fits_at_removed removed
  have full {w : Nat} (hw : w ∈ f.distinctVars) (seen : localName w 0 ∈ inside)
      (outside : port ∉ vertices w) : False := by
    have sub := surviving_vertices fit.2.2.2 hw (show 0 < 9 by decide) seen
    rw [Finset.erase_eq_of_notMem outside] at sub
    have size := (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans fit.2.2.1)
    rw [vertices_card] at size
    omega
  by_cases borderHere : port ∈ vertices v
  · obtain ⟨w,different,edge,hw⟩ := source_link wide hv
    have off : port ∉ vertices w := fun h => disjoint_vertices different.symm borderHere h
    have nameOff : localName w 0 ≠ port := fun eq => off (in_vertices.mpr ⟨0,by decide,eq⟩)
    exact full hw (follows fit.2.2.2 edge hit nameOff) off
  · exact full (CNF.mem_distinctVars.mpr hv) hit borderHere

private theorem filter_dedup (p : Clause Nat → Bool) (f : CNF Nat) :
    f.dedup.filter p = (f.filter p).dedup := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    by_cases hit : p r <;> by_cases listed : r ∈ f <;>
      simp [hit,listed,ih,List.mem_filter]

/-- The actual preprocessing returns precisely the deduplicated source rows in their original order. -/
theorem recover (f : CNF Nat) (wide : ∀ r ∈ f, 2 ≤ (support r).card) :
    NeutralFlood.prepare 8 (pad f).dedup = (f.relabel home).dedup := by
  let deleted := NeutralFlood.removed 8 (pad f).dedup
  let keep := fun r => !touches deleted r
  have keepCore : (f.relabel home).filter keep = f.relabel home := by
    apply List.filter_eq_self.mpr
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have outside : r.relabel home ∈ outsideRows (f.relabel home) deleted := by
      refine mem_outside.mpr ⟨hq,fun l hl => ?_⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      exact home_kept wide (occurs hr hp)
    exact (List.mem_filter.mp outside).2
  have dropExtras : (f.distinctVars.flatMap gadget).filter keep = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q kept
    obtain ⟨used,_⟩ := List.mem_filter.mp kept
    obtain ⟨v,hv,added⟩ := List.mem_flatMap.mp used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp added
    obtain ⟨l,hl,off⟩ := table_private hr
    have away := (mem_outside.mp (show r.relabel (localName v) ∈
      outsideRows (f.distinctVars.flatMap gadget) deleted from kept)).2
    exact away (localName v l.1,l.2) (List.mem_map_of_mem (f := Prod.map _ id) hl)
      (private_removed hv (table_name hr hl) off)
  change (pad f).dedup.filter keep = _
  rw [filter_dedup]
  change (((f.relabel home) ++ f.distinctVars.flatMap gadget).filter keep).dedup = _
  rw [List.filter_append,keepCore,dropExtras,List.append_nil]


open SemanticPivotFactor
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

/-- Apply the existing incidence scan directly to every input of the preceding hard image. -/
def recovered (f : CNF Nat) : CNF Nat := NeutralFlood.prepare 8 (HardImage.image f)

private theorem source_linear (f : CNF Nat) : HornPair.LinearThree (HardImage.source f) := by
  unfold HardImage.source
  exact (LinearEncoding.reduce_linear _).1

attribute [local irreducible] HardImage.source

theorem recovered_rows (f : CNF Nat) :
    recovered f = ((HardImage.source f).relabel home).dedup := by
  have shape := source_linear f
  unfold recovered HardImage.image
  exact recover (HardImage.source f) fun r hr => by rw [(shape.1 r hr).2]; decide

theorem recovered_linear (f : CNF Nat) : HornPair.LinearThree (recovered f) := by
  have shape := source_linear f
  have injective : Function.Injective home := by
    intro v w same
    rw [home_local,home_local] at same
    exact (address_eq (by decide) (by decide) same).1
  have renamed := LinearEncoding.relabel_linear shape injective
  rw [recovered_rows]
  exact ⟨fun r hr => renamed.1 r (List.mem_dedup.mp hr),
    fun r hr q hq ne => renamed.2 r (List.mem_dedup.mp hr) q (List.mem_dedup.mp hq) ne⟩

theorem recovered_sat (f : CNF Nat) : (recovered f).Satisfiable ↔ f ∈ ThreeSAT :=
  (NeutralFlood.prepare_sat 8 (HardImage.image f)).trans (HardImage.image_sat f)

theorem recovered_poly : ComputableInPolyTime recovered encCNF encCNF :=
  (NeutralFlood.prepare_poly 8).comp HardImage.image_poly

theorem recovered_reduction : PolyTimeReducible encCNF encCNF ThreeSAT ThreeSAT := by
  refine ⟨recovered,recovered_poly,fun f => ?_⟩
  have narrow : ∀ r ∈ recovered f, r.length ≤ 3 := fun r hr => ((recovered_linear f).1 r hr).1.le
  exact ⟨fun yes => ⟨narrow,(recovered_sat f).mpr yes⟩,fun yes => (recovered_sat f).mp yes.2⟩

theorem P_eq_NP_of_recovered_solver (ask : CNF Nat → Bool)
    (time : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, ask (recovered f) = true ↔ (recovered f).Satisfiable)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ recovered) (time.comp recovered_poly)
    (fun f => (correct f).trans (recovered_sat f)) enc

end CanonicalResidual.MonochromaticLinearPadding.Recovery
