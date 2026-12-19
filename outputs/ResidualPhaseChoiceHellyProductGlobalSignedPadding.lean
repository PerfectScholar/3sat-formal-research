import ResidualPhaseChoiceHellyProductGlobalSignedImage
import ResidualPhaseChoiceHellyProductGlobalSignedNative
import ResidualIncidenceAutarkyNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data supports)
open Barrier
open Barrier.Entry (key key_injective)
open Barrier.DistinctEntry
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_valid)
open Exterior (variable_of_id physical_class retained_transfer)
open MaximalSupports (retained)

set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

attribute [local irreducible] localQuery initialQuery MaximalSupports.retained

def input (f : CNF Nat) : CNF Nat := padded (legalize f)
private def first (i : Fin 2) : Nat := 2*i.val
private def rowIndex (i : Fin 2) (b : Bool) : Nat := first i + if b then 0 else 1

private theorem row_index_bound (f : CNF Nat) (i : Fin 2) (b : Bool) :
    rowIndex i b < (input f).length := by
  have small := i.isLt
  cases b <;> simp [input,padded,padding,rowIndex,first] <;> omega

private theorem row_at_pad (f : CNF Nat) (i : Fin 2) (b : Bool) :
    (input f)[rowIndex i b]'(row_index_bound f i b) = [(first i,b),(first i+1,b)] := by
  fin_cases i <;> cases b <;> rfl

private theorem touching_pad_has_sources {f : CNF Nat} {i : Fin 2} {j : Nat} (hj : j < (input f).length)
    {l : Lit} (hl : l ∈ (input f)[j]) (here : l.1 = first i ∨ l.1 = first i+1) :
    ∃ b, (input f)[j] = [(first i,b),(first i+1,b)] := by
  have low : l.1 < 4 := by
    have small := i.isLt
    unfold first at here
    omega
  by_cases inPads : j < 4
  · interval_cases j <;> fin_cases i <;>
      simp [input,padded,padding,first] at hl here ⊢ <;> aesop
  · have more : padding.length ≤ j := by simpa [padding] using (Nat.le_of_not_gt inPads)
    have fromTail : (input f)[j] ∈ (legalize f).relabel (·+4) := by
      rw [show (input f)[j] = _ from List.getElem_append_right more]
      exact List.getElem_mem _
    obtain ⟨r,_,eq⟩ := List.mem_map.mp fromTail
    rw [← eq] at hl
    obtain ⟨⟨v,b⟩,_,rfl⟩ := List.mem_map.mp hl
    change v+4 < 4 at low
    omega

theorem witness_source (f : CNF Nat) {w : Lit} (present : w ∈ witnesses (reduceDistinct f)) :
    ∃ j, ∃ h : j < (input f).length,
      ∀ a ∈ (localQuery (input f)).2.2, ∀ k < 3,
        w ∈ blockers (reduceDistinct f) (aliasOffer a k) ↔ a.2 ∈ (input f)[j]'h := by
  let g := input f
  let dst := initialQuery g
  have exp := query_expansion g
  have used : w ∈ retained dst := List.mem_dedup.mp present
  obtain ⟨v,hv,c,hc,rfl⟩ := (exp.menu w).mp (MaximalSupports.retained_subset dst used)
  rw [query_values] at hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have below := List.mem_range.mp hj
  refine ⟨j,below,fun a live k hk => ?_⟩
  rw [mem_blockers]
  change (_ ∧ supports dst.1 (aliasValue (j,true) c) (aliasOffer a k) = false) ↔ _
  rw [exp.permits _ (by rw [query_values]; exact List.mem_map_of_mem hj) a live c hc k hk]
  constructor
  · rintro ⟨_,miss⟩
    by_contra no
    exact Bool.false_ne_true (miss.symm.trans ((clause_support_iff live below).mpr no))
  · intro yes
    refine ⟨used,?_⟩
    exact Bool.eq_false_iff.mpr fun on => (clause_support_iff live below).mp on yes

private theorem physical_pool {f : CNF Nat} {a : Choice} (ha : a ∈ (localQuery (input f)).2.2) :
    aliasOffer a 0 ∈ (reduceDistinct f).2.2 :=
  ((query_expansion (input f)).pool _).mpr ⟨a,ha,0,by decide,rfl⟩

private theorem old_variable_eq {f : CNF Nat} {a b : Choice}
    (ha : a ∈ (localQuery (input f)).2.2) (hb : b ∈ (localQuery (input f)).2.2) {i j : Nat}
    (hi : i < 3) (hj : j < 3) (eq : classOf (reduceDistinct f) (aliasOffer a i) =
      classOf (reduceDistinct f) (aliasOffer b j)) : a.2.1 = b.2.1 := by
  have exp := query_expansion (input f)
  exact variable_of_id ha hb ((physical_class ((exp.pool _).mpr ⟨a,ha,i,hi,rfl⟩)
    ((exp.pool _).mpr ⟨b,hb,j,hj,rfl⟩)).mp eq)

private def bitFor (d : Data) (a : Choice) : Bool :=
  decide (blockers d a ≠ (profiles d (classOf d a)).headD [])

private theorem emits {f : CNF Nat} {w : Lit} {a : Choice}
    (alive : a ∈ (reduceDistinct f).2.2) (blocks : w ∈ blockers (reduceDistinct f) a) :
    (key (classOf (reduceDistinct f) a),bitFor (reduceDistinct f) a) ∈ clause (reduceDistinct f) w := by
  have label : classOf (reduceDistinct f) a ∈ keys (tagged (reduceDistinct f)) :=
    List.mem_dedup.mpr (List.mem_map_of_mem (tagged_spec.mpr ⟨alive,rfl⟩))
  refine mem_clause.mpr ⟨_,label,rfl,?_⟩
  unfold bitFor
  rw [read_of_profile (potential_width (distinct_binary_profiles f) label)
    (mem_profiles.mpr ⟨a,alive,rfl,rfl⟩)]
  exact blocks

private theorem has_name {r : Clause Nat} {v : Nat} :
    IncidenceAutarky.hasName r v = true ↔ ∃ b,(v,b) ∈ r := by
  constructor
  · intro h
    obtain ⟨⟨w,b⟩,used,same⟩ := List.any_eq_true.mp h
    exact ⟨b,beq_iff_eq.mp same ▸ used⟩
  · rintro ⟨b,used⟩
    exact List.any_eq_true.mpr ⟨(v,b),used,beq_iff_eq.mpr rfl⟩

def Represents (f : CNF Nat) (v name : Nat) : Prop :=
  ∃ a ∈ (localQuery (input f)).2.2, a.2.1 = v ∧ key (classOf (reduceDistinct f) (aliasOffer a 0)) = name

theorem represents_unique {f : CNF Nat} {x y k : Nat}
    (one : Represents f x k) (two : Represents f y k) : x = y := by
  obtain ⟨a,ha,l,keys⟩ := one
  obtain ⟨b,hb,r,keys'⟩ := two
  have same := key_injective (keys.trans keys'.symm)
  exact l.symm.trans ((old_variable_eq ha hb (by decide : 0 < 3) (by decide : 0 < 3) same).trans r)

theorem erase_padding_pair (f : CNF Nat) (i : Fin 2) :
    ∃ x y : Nat, Represents f (first i) x ∧ Represents f (first i+1) y ∧
      x ∈ (signed (reduceDistinct f)).vars ∧ y ∈ (signed (reduceDistinct f)).vars ∧
      x ∉ (IncidenceAutarky.erase (signed (reduceDistinct f))).vars ∧
      y ∉ (IncidenceAutarky.erase (signed (reduceDistinct f))).vars := by
  classical
  let g := input f
  let d := reduceDistinct f
  let formula := signed d
  let u := first i
  let v := u+1
  have source (b : Bool) : ∃ a ∈ (localQuery g).2.2, a.2 = (u,b) :=
    offer_of_literal (row_index_bound f i b) (by rw [row_at_pad]; exact List.mem_cons_self)
  have target (b : Bool) : ∃ a ∈ (localQuery g).2.2, a.2 = (v,b) :=
    offer_of_literal (row_index_bound f i b) (by rw [row_at_pad]; simp [v,u])
  let A b := Classical.choose (source b)
  let B b := Classical.choose (target b)
  have as (b : Bool) : A b ∈ (localQuery g).2.2 ∧ (A b).2 = (u,b) :=
    Classical.choose_spec (source b)
  have bs (b : Bool) : B b ∈ (localQuery g).2.2 ∧ (B b).2 = (v,b) :=
    Classical.choose_spec (target b)
  let kx := classOf d (aliasOffer (A true) 0)
  let ky := classOf d (aliasOffer (B true) 0)
  let x := key kx
  let y := key ky
  have labelX (b : Bool) : classOf d (aliasOffer (A b) 0) = kx := by
    apply (physical_class (physical_pool (as b).1) (physical_pool (as true).1)).mpr
    apply same_id_of_variable (as b).1 (as true).1
    rw [(as b).2,(as true).2]
  have labelY (b : Bool) : classOf d (aliasOffer (B b) 0) = ky := by
    apply (physical_class (physical_pool (bs b).1) (physical_pool (bs true).1)).mpr
    apply same_id_of_variable (bs b).1 (bs true).1
    rw [(bs b).2,(bs true).2]
  have different : x ≠ y := by
    intro same
    have old := old_variable_eq (as true).1 (bs true).1 (by decide : 0 < 3) (by decide : 0 < 3)
      (key_injective same)
    rw [(as true).2,(bs true).2] at old
    change u = u+1 at old
    omega
  let ax b := bitFor d (aliasOffer (A b) 0)
  let by_ b := bitFor d (aliasOffer (B b) 0)
  have litX (w : Lit) (b : Bool) (hit : w ∈ blockers d (aliasOffer (A b) 0)) :
      (x,ax b) ∈ clause d w := by
    have raw := emits (physical_pool (as b).1) hit
    change (key (classOf d (aliasOffer (A b) 0)),ax b) ∈ clause d w at raw
    rw [labelX b] at raw
    exact raw
  have litY (w : Lit) (b : Bool) (hit : w ∈ blockers d (aliasOffer (B b) 0)) :
      (y,by_ b) ∈ clause d w := by
    have raw := emits (physical_pool (bs b).1) hit
    change (key (classOf d (aliasOffer (B b) 0)),by_ b) ∈ clause d w at raw
    rw [labelY b] at raw
    exact raw
  have names {w : Lit} (present : w ∈ witnesses d) {k : Choice} {b : Bool}
      (hit : (key k,b) ∈ clause d w) :
      ∃ a ∈ (localQuery g).2.2, ∃ j < 3, classOf d (aliasOffer a j) = k ∧
        w ∈ blockers d (aliasOffer a j) := by
    obtain ⟨k',hk,same,yes⟩ := mem_clause.mp hit
    have equal : k' = k := key_injective same
    subst k'
    obtain ⟨p,hp,label,repr⟩ := read_live hk b
    obtain ⟨a,ha,j,hj,rfl⟩ := ((query_expansion g).pool p).mp hp
    exact ⟨a,ha,j,hj,label,repr.symm ▸ yes⟩
  have both {w : Lit} (hw : w ∈ witnesses d)
      (touched : IncidenceAutarky.hasName (clause d w) x = true ∨
        IncidenceAutarky.hasName (clause d w) y = true) :
      ∃ b,(x,ax b) ∈ clause d w ∧ (y,by_ b) ∈ clause d w := by
    obtain ⟨j,hj,trace⟩ := witness_source f hw
    have pad : ∃ b, g[j]'hj = [(u,b),(v,b)] := by
      rcases touched with left | right
      · obtain ⟨b,hit⟩ := has_name.mp left
        obtain ⟨a,ha,c,hc,label,blocked⟩ := names hw hit
        have eq := old_variable_eq ha (as true).1 hc (by decide : 0 < 3) label
        exact touching_pad_has_sources hj ((trace a ha c hc).mp blocked)
          (Or.inl (eq.trans (congrArg Prod.fst (as true).2)))
      · obtain ⟨b,hit⟩ := has_name.mp right
        obtain ⟨a,ha,c,hc,label,blocked⟩ := names hw hit
        have eq := old_variable_eq ha (bs true).1 hc (by decide : 0 < 3) label
        exact touching_pad_has_sources hj ((trace a ha c hc).mp blocked)
          (Or.inr (eq.trans (congrArg Prod.fst (bs true).2)))
    obtain ⟨b,same⟩ := pad
    refine ⟨b,litX w b ((trace _ (as b).1 0 (by decide)).mpr ?_),
      litY w b ((trace _ (bs b).1 0 (by decide)).mpr ?_)⟩
    · rw [(as b).2,same]
      exact List.mem_cons_self
    · rw [(bs b).2,same]
      simp
  have vars : x ∈ formula.vars ∧ y ∈ formula.vars := by
    have exp := query_expansion g
    have idx : rowIndex i true < 4 := by
      have bound := i.isLt
      simp [rowIndex,first]
      omega
    have old := padding_retained (f := legalize f) (fun r hr => (legalize_valid f r hr).1) idx
    obtain ⟨w,hw,keep⟩ := retained_transfer exp old
    have member : w ∈ witnesses d := List.mem_dedup.mpr hw
    have hitA : w ∈ blockers d (aliasOffer (A true) 0) := by
      apply mem_blockers.mpr
      refine ⟨hw,?_⟩
      change supports (initialQuery g).1 w (aliasOffer (A true) 0) = false
      rw [keep _ (as true).1 0 (by decide)]
      apply Bool.eq_false_iff.mpr
      intro fail
      exact ((clause_support_iff (as true).1 (row_index_bound f i true)).mp fail)
        (by rw [(as true).2,row_at_pad]; exact List.mem_cons_self)
    have occurs : clause d w ∈ formula := List.mem_map_of_mem member
    have xSeen : x ∈ formula.vars := CNF.mem_vars.mpr ⟨_,occurs,ax true,litX w true hitA⟩
    obtain ⟨b,_,yLit⟩ := both member (Or.inl (has_name.mpr ⟨_,litX w true hitA⟩))
    exact ⟨xSeen,CNF.mem_vars.mpr ⟨_,occurs,by_ b,yLit⟩⟩
  have same : IncidenceAutarky.same formula x y = true := by
    apply (IncidenceAutarky.same_exact ..).mpr
    intro r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro seen
      obtain ⟨b,_,hy⟩ := both hw (Or.inl seen)
      exact has_name.mpr ⟨by_ b,hy⟩
    · intro seen
      obtain ⟨b,hx,_⟩ := both hw (Or.inr seen)
      exact has_name.mpr ⟨ax b,hx⟩
  let group := IncidenceAutarky.zone formula x
  have xIn : x ∈ group := List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr vars.1,
    (IncidenceAutarky.same_exact ..).mpr (fun _ _ => rfl)⟩
  have yIn : y ∈ group := List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr vars.2,same⟩
  have drop : group ∈ IncidenceAutarky.selected formula := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_dedup.mpr (List.mem_map_of_mem (CNF.mem_distinctVars.mpr vars.1)),?_⟩
    apply (IncidenceAutarky.missing_exact (IncidenceAutarky.zone_nodup formula x)
      (IncidenceAutarky.zone_covers formula x)).mpr
    let u n := if n = x then ax true else by_ false
    refine ⟨u,fun r hr touch => ?_⟩
    have includes := IncidenceAutarky.zone_covers formula x r hr touch x xIn
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,lhs,rhs⟩ := both hw (Or.inl includes)
    apply (Clause.eval_eq_true_iff ..).mpr
    cases b
    · exact ⟨(y,by_ false),List.mem_filter.mpr ⟨rhs,List.contains_iff_mem.mpr yIn⟩,
        by simp [u,different.symm]⟩
    · exact ⟨(x,ax true),List.mem_filter.mpr ⟨lhs,List.contains_iff_mem.mpr xIn⟩,
        by simp [u]⟩
  have gone (n : Nat) (inGroup : n ∈ group) : n ∉ (IncidenceAutarky.erase formula).vars := by
    intro seen
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp seen
    have kept := (List.mem_filter.mp hr).2
    have erased : (IncidenceAutarky.selected formula).any (fun p => IncidenceAutarky.touch p r) = true :=
      List.any_eq_true.mpr ⟨group,drop,List.any_eq_true.mpr ⟨(n,b),hl,List.contains_iff_mem.mpr inGroup⟩⟩
    simp [IncidenceAutarky.kept,erased] at kept
  exact ⟨x,y,⟨A true,(as true).1,congrArg Prod.fst (as true).2,rfl⟩,
    ⟨B true,(bs true).1,congrArg Prod.fst (bs true).2,rfl⟩,vars.1,vars.2,gone x xIn,gone y yIn⟩

def residual (f : CNF Nat) : CNF Nat := IncidenceAutarky.erase (signed (reduceDistinct f))

theorem erases_four (f : CNF Nat) :
    ∃ ns : List Nat, ns.Nodup ∧ ns.length = 4 ∧
      ∀ n ∈ ns, n ∈ (signed (reduceDistinct f)).vars ∧ n ∉ (residual f).vars := by
  obtain ⟨x,y,hx,hy,xLive,yLive,xGone,yGone⟩ := erase_padding_pair f ⟨0,by decide⟩
  obtain ⟨z,w,hz,hw,zLive,wLive,zGone,wGone⟩ := erase_padding_pair f ⟨1,by decide⟩
  change Represents f 0 x at hx
  change Represents f 1 y at hy
  change Represents f 2 z at hz
  change Represents f 3 w at hw
  have apart {n m a b : Nat} (ha : Represents f n a) (hb : Represents f m b) (ne : n ≠ m) :
      a ≠ b := fun same => ne (represents_unique ha (same.symm ▸ hb))
  have xy := apart hx hy (by decide)
  have xz := apart hx hz (by decide)
  have xw := apart hx hw (by decide)
  have yz := apart hy hz (by decide)
  have yw := apart hy hw (by decide)
  have zw := apart hz hw (by decide)
  refine ⟨[x,y,z,w],by simp [xy,xz,xw,yz,yw,zw],rfl,?_⟩
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨xLive,xGone⟩
  · exact ⟨yLive,yGone⟩
  · exact ⟨zLive,zGone⟩
  · exact ⟨wLive,wGone⟩

theorem residual_exact (f : CNF Nat) : (residual f).Satisfiable ↔ f ∈ ThreeSAT :=
  (IncidenceAutarky.erase_sat _).trans (distinct_signed_exact f)

open Turing.MultiTapeTM in
theorem residual_poly : ComputableInPolyTime residual encCNF encCNF :=
  IncidenceAutarky.erase_poly.comp signed_image_poly

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed

