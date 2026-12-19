import ResidualPhaseChoiceHellyProductEntryRoute
import ResidualPhaseChoiceHellyProductEntryNative

/-! Distinct aliases make the three-positive test fail on live choices.
Negative constraints are shared through the original variable names. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice Domain State offer options allowed)
open BinaryAffine (Lit)
open BoundaryStates (Fits)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange

def offsets : List Nat := [0,1,2]

def name (v i : Nat) : Nat := 3*v+i

def aliasLit (l : Lit) (i : Nat) : Lit := (name l.1 i,l.2)

def aliasOffer (a : Choice) (i : Nat) : Choice := (a.1,(name (Entry.key a) i,true))

def copies (a : Choice) : List Nat := offsets.map (name (Entry.key a))

def words (r : Domain) : List Nat := r.1.flatMap (copies ∘ offer r)

def aliasDomain (r : Domain) : Domain := ((words r).map (·,true), r.2)

def demand (r : Domain) : AffineEquation Nat := ⟨words r,true⟩

def aliases : Clause Nat → CNF Nat
  | [a] => offsets.map (fun i => [aliasLit a i])
  | [a,b] => offsets.flatMap (fun i => offsets.map fun j => [aliasLit a i,aliasLit b j])
  | _ => []

def base (f : CNF Nat) : CNF Nat := (Entry.base f).flatMap aliases

def job (f : CNF Nat) : DemandRadius.Job := ((rows f).map demand,base f)

def shared (f : CNF Nat) : CNF Nat := BinaryAffine.summary (base f) (DemandRadius.names (job f))

def compiled (f : CNF Nat) : CNF Nat := DemandRadius.rows (job f) (shared f)

def initial (f : CNF Nat) : State := ChoicePair.start (shared f) (ChoicePath.remaining (compiled f))

def unpack (u : Nat → Bool) (v : Nat) : Bool := offsets.any (fun i => u (name v i))

set_option maxHeartbeats 780000
set_option maxRecDepth 4500

theorem offset_iff (i : Nat) : i ∈ offsets ↔ i < 3 := by simp [offsets]; omega

theorem name_div (v : Nat) {i : Nat} (hi : i < 3) : name v i / 3 = v := by
  unfold name
  omega

theorem name_inj {v w i j : Nat} (hi : i < 3) (hj : j < 3) (eq : name v i = name w j) : v = w ∧ i = j := by
  have divEq : name v i / 3 = name w j / 3 := congrArg (· / 3) eq
  rw [name_div v hi,name_div w hj] at divEq
  subst w
  exact ⟨rfl,by simp only [name,Nat.add_left_cancel_iff] at eq; exact eq⟩

theorem alias_inj {a b : Choice} {i j : Nat} (hi : i < 3) (hj : j < 3)
    (eq : aliasOffer a i = aliasOffer b j) : a = b ∧ i = j := by
  have nameEq : name (Entry.key a) i = name (Entry.key b) j := congrArg (fun p : Choice => p.2.1) eq
  obtain ⟨keys,idx⟩ := name_inj hi hj nameEq
  exact ⟨Entry.key_injective keys,idx⟩

theorem mem_words {r : Domain} {v : Nat} : v ∈ words r ↔ ∃ l ∈ r.1, ∃ i < 3, name (Entry.key (offer r l)) i = v := by
  simp only [words,List.mem_flatMap,Function.comp_apply,copies,List.mem_map,offset_iff]

theorem mem_alias_domain {r : Domain} {l : Lit} : l ∈ (aliasDomain r).1 ↔
    ∃ x ∈ r.1, ∃ i < 3, (aliasOffer (offer r x) i).2 = l := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,hx,i,hi,rfl⟩ := mem_words.mp hv
    exact ⟨x,hx,i,hi,rfl⟩
  · rintro ⟨x,hx,i,hi,rfl⟩
    exact List.mem_map_of_mem (mem_words.mpr ⟨x,hx,i,hi,rfl⟩)

theorem mem_alias_options {rs : List Domain} {a : Choice} : a ∈ options (rs.map aliasDomain) ↔
    ∃ b ∈ options rs, ∃ i < 3, aliasOffer b i = a := by
  constructor
  · intro used
    obtain ⟨r,hr,live⟩ := List.mem_flatMap.mp used
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp live
    obtain ⟨v,hv,i,hi,rfl⟩ := mem_alias_domain.mp hl
    exact ⟨_,ChoicePair.offer_mem hd hv,i,hi,rfl⟩
  · rintro ⟨b,hb,i,hi,rfl⟩
    obtain ⟨r,hr,live⟩ := List.mem_flatMap.mp hb
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp live
    exact ChoicePair.offer_mem (List.mem_map_of_mem (f := aliasDomain) hr)
      (mem_alias_domain.mpr ⟨l,hl,i,hi,rfl⟩)

private theorem aliases_thin (r : Clause Nat) {s : Clause Nat} (hs : s ∈ aliases r) : s.length ≤ 2 := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
  · simp [aliases] at hs
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact Nat.le_succ 1
  · obtain ⟨i,_,found⟩ := List.mem_flatMap.mp hs
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp found
    exact Nat.le_refl 2
  · simp [aliases] at hs

theorem base_binary {f : CNF Nat} {r : Clause Nat} (hr : r ∈ base f) : r.length ≤ 2 := by
  obtain ⟨s,_,found⟩ := List.mem_flatMap.mp hr
  exact aliases_thin s found

private theorem any_unpacked (u : Nat → Bool) (v : Nat) : unpack u v = true ↔ ∃ i < 3, u (name v i) = true := by
  simp only [unpack,List.any_eq_true,offset_iff]

private theorem evaluate_aliases (u : Nat → Bool) {r : Clause Nat} (nonempty : r ≠ []) (thin : r.length ≤ 2)
    (negative : ∀ l ∈ r, l.2 = false) : (aliases r).eval u = true ↔ r.eval (unpack u) = true := by
  rcases r with _ | ⟨⟨v,x⟩,_ | ⟨⟨w,y⟩,_ | ⟨c,tail⟩⟩⟩
  · exact (nonempty rfl).elim
  · have neg : x = false := negative _ List.mem_cons_self
    subst x
    simp only [aliases,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
      Literal.eval_eq_true_iff,Bool.or_false,aliasLit,offset_iff]
    constructor
    · intro h
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨i,hi,e⟩ := (any_unpacked u v).mp yes
      exact Bool.false_ne_true ((h i hi).symm.trans e)
    · intro no i hi
      exact Bool.eq_false_iff.mpr (fun e => (Bool.eq_false_iff.mp no) ((any_unpacked u v).mpr ⟨i,hi,e⟩))
  · have neg : x = false := negative _ List.mem_cons_self
    have neg' : y = false := negative (w,y) (by simp)
    subst x y
    simp only [aliases,CNF.eval_eq_true_iff,List.forall_mem_flatMap,List.forall_mem_map,Clause.eval_cons,
      Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true,aliasLit,offset_iff]
    constructor
    · intro all
      by_cases first : unpack u v = false
      · exact Or.inl first
      · obtain ⟨i,hi,here⟩ := (any_unpacked u v).mp (Bool.eq_true_of_not_eq_false first)
        refine Or.inr (Bool.eq_false_iff.mpr (fun on => ?_))
        obtain ⟨j,hj,there⟩ := (any_unpacked u w).mp on
        exact (all i hi j hj).elim (fun e => Bool.false_ne_true (e.symm.trans here))
          (fun e => Bool.false_ne_true (e.symm.trans there))
    · intro h i hi j hj
      rcases h with no | no
      · exact Or.inl (Bool.eq_false_iff.mpr (fun on => Bool.false_ne_true
          (no.symm.trans ((any_unpacked u v).mpr ⟨i,hi,on⟩))))
      · exact Or.inr (Bool.eq_false_iff.mpr (fun on => Bool.false_ne_true
          (no.symm.trans ((any_unpacked u w).mpr ⟨j,hj,on⟩))))
  · simp only [List.length_cons] at thin
    omega

theorem base_eval (f : CNF Nat) (u : Nat → Bool) : (base f).eval u = true ↔ (Entry.base f).eval (unpack u) = true := by
  simp only [base,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  have form : r ≠ [] ∧ ∀ l ∈ r, l.2 = false := by
    rcases List.mem_cons.mp hr with rfl | rest
    · simp
    · obtain ⟨a,_,hits⟩ := List.mem_flatMap.mp rest
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hits
      simp
  rw [← evaluate_aliases u form.1 (Entry.base_binary hr) form.2,CNF.eval_eq_true_iff]

def extend (u : Nat → Bool) : Nat → Bool := fun v => u (v / 3)

theorem unpack_extend (u : Nat → Bool) : unpack (extend u) = u := by
  funext v
  cases h : u v with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨i,hi,found⟩ := (any_unpacked (extend u) v).mp yes
    exact Bool.false_ne_true (by simpa only [extend,name_div v hi,h] using found)
  | true =>
    exact (any_unpacked (extend u) v).mpr ⟨0,by decide,by simpa only [extend,name_div v (by decide : 0 < 3)] using h⟩

theorem extend_model {f : CNF Nat} {u : Nat → Bool} (model : (Entry.base f).eval u = true) : (base f).eval (extend u) = true := by
  exact (base_eval f _).mpr (by rw [unpack_extend]; exact model)

theorem base_live (f : CNF Nat) : (base f).Satisfiable :=
  ⟨extend (fun _ => false),extend_model ((Entry.base_eval f _).mpr ⟨rfl,by simp⟩)⟩

theorem base_pins {f : CNF Nat} {a b : Choice} (ha : a ∈ options (rows f)) (hb : b ∈ options (rows f))
    {i j : Nat} (hi : i < 3) (hj : j < 3) :
    (∃ u : Nat → Bool, (base f).eval u = true ∧ Fits u [(aliasOffer a i).2,(aliasOffer b j).2]) ↔ Entry.rejects f a b = false := by
  rw [← Entry.base_pins f a b ha hb]
  constructor
  · rintro ⟨u,yes,hit⟩
    have pickedA := hit (aliasOffer a i).2 (by simp)
    have pickedB := hit (aliasOffer b j).2 (by simp)
    refine ⟨unpack u,(base_eval f u).mp yes,?_⟩
    intro l hl
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact (any_unpacked u (Entry.key a)).mpr ⟨i,hi,pickedA⟩
    · exact (any_unpacked u (Entry.key b)).mpr ⟨j,hj,pickedB⟩
  · rintro ⟨u,yes,hit⟩
    refine ⟨extend u,extend_model yes,?_⟩
    intro l hl
    rcases List.mem_pair.mp hl with rfl | rfl
    · change u (name (Entry.key a) i / 3) = true
      rw [name_div _ hi]
      exact hit (Entry.key a,true) (by simp)
    · change u (name (Entry.key b) j / 3) = true
      rw [name_div _ hj]
      exact hit (Entry.key b,true) (by simp)

private theorem row_nonempty {f : CNF Nat} {r : Domain} (hr : r ∈ rows f) : r.1 ≠ [] := by
  rcases List.mem_cons.mp hr with rfl | later
  · simp [pivot,privateVals]
  rcases List.mem_append.mp later with ha | ext
  · simp only [anchorRows,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp
  · obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp ext
    simp [variableRow]

private theorem row_nodup {f : CNF Nat} {r : Domain} (hr : r ∈ rows f) : r.1.Nodup := by
  rcases List.mem_cons.mp hr with rfl | later
  · have distinct : (List.range f.length).Nodup := List.nodup_range
    have clause : (clauseVals f).Nodup := distinct.map (fun _ _ eq => congrArg Prod.fst eq)
    simpa [pivot,privateVals,clauseVals] using clause
  rcases List.mem_append.mp later with ha | ext
  · simp only [anchorRows,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp
  · obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp ext
    simp [variableRow]

theorem words_nodup {r : Domain} (nd : r.1.Nodup) : (words r).Nodup := by
  rw [words,List.nodup_flatMap]
  refine ⟨fun l _ => (by decide : offsets.Nodup).map (fun _ _ eq => Nat.add_left_cancel eq),?_⟩
  apply nd.imp
  intro a b different
  apply List.disjoint_left.mpr
  intro n ha hb
  obtain ⟨i,hi,eqi⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,eqj⟩ := List.mem_map.mp hb
  have names := (name_inj ((offset_iff i).mp hi) ((offset_iff j).mp hj) (eqi.trans eqj.symm)).1
  exact different (congrArg Prod.snd (Entry.key_injective names))

theorem job_distinct (f : CNF Nat) : ∀ e ∈ (job f).1, e.vars.Nodup := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact words_nodup (row_nodup hr)

theorem job_scopes_disjoint (f : CNF Nat) : (job f).1.Pairwise (fun e d => List.Disjoint e.vars d.vars) := by
  have unique : ((rows f).map Prod.snd).Nodup := by
    nth_rw 1 [← Entry.rows_indexed f]
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  apply List.pairwise_map.mpr
  exact (List.pairwise_map.mp unique).imp (fun {r s} different => List.disjoint_left.mpr (fun n hr hs => by
    obtain ⟨l,_,i,hi,eqi⟩ := mem_words.mp hr
    obtain ⟨b,_,j,hj,eqj⟩ := mem_words.mp hs
    exact different (congrArg Prod.fst (Entry.key_injective (name_inj hi hj (eqi.trans eqj.symm)).1))))

private theorem demand_scope {f : CNF Nat} {r : Domain} (hr : r ∈ rows f) {v : Nat} (hv : v ∈ words r)
    (b : Bool) : (v,b) ∈ DemandRadius.names (job f) := by
  exact ConsequenceClosure.signedNames_mem.mpr (List.mem_dedup.mpr (List.mem_append_right _
    (XORSAT.mem_labels.mpr ⟨demand r,List.mem_map_of_mem hr,hv⟩)))

attribute [local irreducible] DemandRadius.names BinaryAffine.summary

theorem demand_not_ready {f : CNF Nat} {r : Domain} (hr : r ∈ rows f) : DemandRadius.ready (shared f) (demand r) = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  have small := (DemandRadius.ready_exact.mp ready).2
  obtain ⟨l,live⟩ := List.exists_mem_of_ne_nil _ (row_nonempty hr)
  let a := offer r l
  let p := name (Entry.key a) 0
  let q := name (Entry.key a) 1
  let s := name (Entry.key a) 2
  have wp : p ∈ words r := mem_words.mpr ⟨l,live,0,by decide,rfl⟩
  have wq : q ∈ words r := mem_words.mpr ⟨l,live,1,by decide,rfl⟩
  have ws : s ∈ words r := mem_words.mpr ⟨l,live,2,by decide,rfl⟩
  have cut := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp small p wp) q wq) s ws
  have distinct : DemandRadius.apart p q s = true := by
    have pq : p ≠ q := by dsimp [p,q,name]; omega
    have ps : p ≠ s := by dsimp [p,s,name]; omega
    have qs : q ≠ s := by dsimp [q,s,name]; omega
    simp only [DemandRadius.apart,bne_iff_ne.mpr pq,bne_iff_ne.mpr ps,bne_iff_ne.mpr qs,Bool.true_and]
  have blocked : BinaryAffine.blocked (shared f) [(p,true),(q,true),(s,true)] = true := by
    simpa only [DemandRadius.tripleTest,distinct,Bool.not_true,Bool.false_or] using cut
  have scope : ∀ l ∈ ([(p,true),(q,true),(s,true)] : List Lit), Unate.flip l ∈ DemandRadius.names (job f) := by
    intro w seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact demand_scope hr wp false
    · exact demand_scope hr wq false
    · exact demand_scope hr ws false
  obtain ⟨u,model,yes⟩ := (Entry.base_pins f a a (ChoicePair.offer_mem hr live) (ChoicePair.offer_mem hr live)).mpr
    (by simp [Entry.rejects])
  have chosen : u (Entry.key a) = true := yes (Entry.key a,true) (by simp)
  have all : Fits (extend u) [(p,true),(q,true),(s,true)] := by
    intro w seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact show u (p/3) = true by rw [name_div _ (by decide : 0 < 3)]; exact chosen
    · exact show u (q/3) = true by rw [name_div _ (by decide : 1 < 3)]; exact chosen
    · exact show u (s/3) = true by rw [name_div _ (by decide : 2 < 3)]; exact chosen
  exact (BinaryAffine.summary_blocks_iff (base := base f) (fun _ h => base_binary h) scope).mp blocked
    ⟨extend u,extend_model model,all⟩

theorem compiled_eq (f : CNF Nat) : compiled f = (rows f).map (fun r => (aliasDomain r).1) := by
  have same (r : Domain) (hr : r ∈ rows f) : DemandRadius.compileRow (shared f) (demand r) = [(aliasDomain r).1] := by
    rw [DemandRadius.compileRow,demand_not_ready hr]
    rfl
  change ((((rows f).map demand).flatMap (DemandRadius.compileRow (shared f))).dedup) = _
  rw [List.flatMap_map,List.flatMap_congr (fun r hr => same r hr)]
  have eq (ls : List Domain) : ls.flatMap (fun r => [(aliasDomain r).1]) = ls.map (fun r => (aliasDomain r).1) := by
    induction ls with
    | nil => rfl
    | cons r rest ih => simp [ih]
  rw [eq,List.dedup_eq_self]
  have ids : ((rows f).map Prod.snd).Nodup := by
    nth_rw 1 [← Entry.rows_indexed f]
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  apply (ids.of_map _).map_on
  intro r hr s hs equal
  obtain ⟨l,live⟩ := List.exists_mem_of_ne_nil _ (row_nonempty hr)
  have pick : (aliasOffer (offer r l) 0).2 ∈ (aliasDomain r).1 := mem_alias_domain.mpr ⟨l,live,0,by decide,rfl⟩
  rw [equal] at pick
  obtain ⟨x,_,i,hi,eq⟩ := mem_alias_domain.mp pick
  have keys : name (Entry.key (offer s x)) i = name (Entry.key (offer r l)) 0 := congrArg Prod.fst eq
  have id : s.2 = r.2 := congrArg Prod.fst (Entry.key_injective (name_inj hi (by decide) keys).1)
  exact (ChoicePair.eq_of_id ids hs hr id).symm

theorem compiled_wide {f : CNF Nat} {r : Clause Nat} (hr : r ∈ compiled f) : 2 < r.length := by
  rw [compiled_eq] at hr
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
  generalize he : d.1 = ls
  cases ls with
  | nil => exact (row_nonempty hd he).elim
  | cons l ls =>
    simp only [aliasDomain,List.length_map,words,he,List.flatMap_cons,List.length_append]
    simp [copies,offsets]
    omega

theorem remaining_eq (f : CNF Nat) : ChoicePath.remaining (compiled f) = compiled f :=
  List.filter_eq_self.mpr (fun _ hr => decide_eq_true (compiled_wide hr))

theorem binary_core_empty (f : CNF Nat) : BinaryAffine.binaryCore (compiled f) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr found
  exact Nat.not_le.mpr (compiled_wide hr) (of_decide_eq_true found)

private theorem offer_scope {f : CNF Nat} {a : Choice} (ha : a ∈ options (rows f)) {i : Nat} (hi : i < 3) :
    Unate.flip (aliasOffer a i).2 ∈ DemandRadius.names (job f) := by
  obtain ⟨r,hr,rest⟩ := List.mem_flatMap.mp ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp rest
  exact demand_scope hr (mem_words.mpr ⟨l,hl,i,hi,rfl⟩) false

private theorem alias_feasible {f : CNF Nat} {a : Choice} (ha : a ∈ options (rows f)) {i : Nat} (hi : i < 3) :
    ChoiceLeaf.feasible (shared f) (aliasOffer a i).2 = true := by
  apply (ChoiceLeaf.feasible_iff (base := base f) (names := DemandRadius.names (job f))
    (fun _ seen => base_binary seen) (offer_scope ha hi)).mpr
  obtain ⟨u,model,fit⟩ := (base_pins ha ha hi hi).mpr (by simp [Entry.rejects])
  exact ⟨u,model,fun l hl => fit l (List.mem_cons_of_mem _ hl)⟩

theorem trim_compiled_eq (f : CNF Nat) : ChoiceLeaf.trim (shared f) (compiled f) = compiled f := by
  rw [compiled_eq]
  unfold ChoiceLeaf.trim
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  apply List.filter_eq_self.mpr
  intro l hl
  obtain ⟨v,hv,i,hi,rfl⟩ := mem_alias_domain.mp hl
  exact alias_feasible (ChoicePair.offer_mem hr hv) hi

theorem initial_rows (f : CNF Nat) : (initial f).1 = (rows f).map aliasDomain := by
  simp only [initial,ChoicePair.start]
  rw [remaining_eq,trim_compiled_eq,compiled_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have eq := congrArg (fun ds : List Domain => ds[i]?) (Entry.rows_indexed f)
    have here : i < (rows f).length := by simpa using hj
    have id : ((rows f)[i]).2 = i := by
      simp [List.getElem?_eq_getElem here] at eq
      exact congrArg Prod.snd eq.symm
    simp [aliasDomain,id]

theorem allowed_initial {f : CNF Nat} {a b : Choice} (ha : a ∈ options (rows f)) (hb : b ∈ options (rows f))
    {i j : Nat} (hi : i < 3) (hj : j < 3) :
    allowed (initial f).2 (aliasOffer a i) (aliasOffer b j) = true ↔ Entry.rejects f a b = false := by
  have rel : (initial f).2 = ChoicePair.initialRelation (shared f) (options ((initial f).1)) := by
    simp only [initial,ChoicePair.start]
  rw [rel,ChoicePair.allowed_initialized,initial_rows]
  have liveA := mem_alias_options.mpr ⟨a,ha,i,hi,rfl⟩
  have liveB := mem_alias_options.mpr ⟨b,hb,j,hj,rfl⟩
  simp only [liveA,liveB,true_and]
  exact (ChoiceLeaf.compatible_iff (base := base f) (names := DemandRadius.names (job f))
    (fun _ seen => base_binary seen) (offer_scope ha hi) (offer_scope hb hj)).trans (base_pins ha hb hi hj)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry
