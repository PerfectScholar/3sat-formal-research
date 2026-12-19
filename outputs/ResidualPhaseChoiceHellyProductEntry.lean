import ResidualPhaseChoiceHellyProductWideBarrier
import ResidualBinaryBankDemandRadiusTernaryDenialProduct
import Mathlib.Data.Nat.Pairing

/-! Realize the product-cover boards as input to the existing affine-demand
compiler. A repeated, pinned-false dummy survives row generation and is
removed by the existing single-option feasibility check. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice Domain State offer options allowed)
open BinaryAffine (Lit)
open BoundaryStates (Fits)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange

def key (a : Choice) : Nat := 2 * Nat.pair a.1 a.2.1 + (if a.2.2 then 2 else 1)

theorem key_positive (a : Choice) : 0 < key a := by
  unfold key
  cases a.2.2 <;> simp

theorem key_injective : Function.Injective key := by
  rintro ⟨r,v,b⟩ ⟨s,w,c⟩ eq
  change 2 * Nat.pair r v + (if b then 2 else 1) =
    2 * Nat.pair s w + (if c then 2 else 1) at eq
  cases b <;> cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq
  · obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair r v = Nat.pair s w by omega)
    rfl
  · omega
  · omega
  · obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair r v = Nat.pair s w by omega)
    rfl

def liftOffer (a : Choice) : Choice := (a.1,(key a,true))

def liftDomain (r : Domain) : Domain := (r.1.map (fun l => (key (offer r l),true)),r.2)

theorem lift_offer_injective : Function.Injective liftOffer := fun _ _ eq => key_injective
  (congrArg (fun a : Choice => a.2.1) eq)

theorem options_lift (ds : List Domain) : options (ds.map liftDomain) = (options ds).map liftOffer := by
  induction ds with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons,ChoicePair.options,List.flatMap_cons,List.map_append,List.map_map]
    rw [show (rest.map liftDomain).flatMap (fun d => d.1.map (offer d)) =
      (rest.flatMap (fun d => d.1.map (offer d))).map liftOffer from ih]
    simp only [liftDomain,List.map_map]
    rfl

def rejects (f : CNF Nat) (a b : Choice) : Bool := a.1 != b.1 && !admitsEdge f (a,b)

def negativePairs (f : CNF Nat) : CNF Nat :=
  let pool := options (rows f)
  pool.flatMap fun a => (pool.filter (rejects f a)).map (fun b => [(key a,false),(key b,false)])

def base (f : CNF Nat) : CNF Nat := [(0,false)] :: negativePairs f

def rowVars (r : Domain) : List Nat := r.1.map (fun l => key (offer r l))

def demandRow (r : Domain) : AffineEquation Nat := ⟨0 :: 0 :: rowVars r,true⟩

def job (f : CNF Nat) : DemandRadius.Job := ((rows f).map demandRow,base f)

def shared (f : CNF Nat) : CNF Nat := BinaryAffine.summary (base f) (DemandRadius.names (job f))

def compiled (f : CNF Nat) : CNF Nat := DemandRadius.rows (job f) (shared f)

def initial (f : CNF Nat) : State := ChoicePair.start (shared f) (ChoicePath.remaining (compiled f))

set_option maxHeartbeats 4400000
set_option maxRecDepth 10000

theorem demand_not_ready (table : CNF Nat) (r : Domain) : DemandRadius.ready table (demandRow r) = false :=
  Bool.eq_false_iff.mpr (fun yes => by
    have distinct := (DemandRadius.ready_exact.mp yes).1
    simp [demandRow] at distinct)

theorem base_binary {f : CNF Nat} {r : Clause Nat} (seen : r ∈ base f) : r.length ≤ 2 := by
  rcases List.mem_cons.mp seen with rfl | found
  · decide
  · obtain ⟨a,_,h⟩ := List.mem_flatMap.mp found
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact Nat.le_refl 2

theorem base_eval (f : CNF Nat) (u : Nat → Bool) : (base f).eval u = true ↔ u 0 = false ∧
    ∀ a ∈ options (rows f), ∀ b ∈ options (rows f), rejects f a b = true → ¬ (u (key a) = true ∧ u (key b) = true) := by
  have pair (a b : Choice) : Clause.eval u [(key a,false),(key b,false)] = true ↔
      ¬ (u (key a) = true ∧ u (key b) = true) := by
    cases ha : u (key a) <;> cases hb : u (key b) <;> simp [Clause.eval_cons,Literal.eval,ha,hb]
  have zero : Clause.eval u [(0,false)] = true ↔ u 0 = false := by simp [Clause.eval_cons]
  simp only [base,CNF.eval_cons,Bool.and_eq_true,zero,CNF.eval_eq_true_iff,negativePairs,List.forall_mem_flatMap,
    List.forall_mem_map,List.mem_filter,pair,and_imp]

theorem rejects_symm (f : CNF Nat) (a b : Choice) : rejects f a b = rejects f b a := by
  by_cases same : a.1 = b.1
  · simp [rejects,same]
  · simp only [rejects,bne_iff_ne.mpr same,bne_iff_ne.mpr (Ne.symm same),Bool.true_and]
    by_cases za : a.1 = 0
    · have zb : b.1 ≠ 0 := fun h => same (za.trans h.symm)
      simp [admitsEdge,za,zb]
    · by_cases zb : b.1 = 0
      · simp [admitsEdge,za,zb]
      · have eq : (a.1 != b.1) = (b.1 != a.1) :=
          (bne_iff_ne.mpr same).trans ((bne_iff_ne.mpr (Ne.symm same)).symm)
        simp [admitsEdge,za,zb,eq]

theorem base_pins (f : CNF Nat) (a b : Choice) (ha : a ∈ options (rows f)) (hb : b ∈ options (rows f)) :
    (∃ u : Nat → Bool, (base f).eval u = true ∧ Fits u [(key a,true),(key b,true)]) ↔ rejects f a b = false := by
  constructor
  · rintro ⟨u,valid,yes⟩
    apply Bool.eq_false_iff.mpr
    intro no
    exact ((base_eval f u).mp valid).2 a ha b hb no
      ⟨yes (key a,true) (by simp),yes (key b,true) (by simp)⟩
  · intro compatible
    let u := fun v => v == key a || v == key b
    refine ⟨u,(base_eval f u).mpr ⟨?_,?_⟩,?_⟩
    · simp [u,(Nat.ne_of_gt (key_positive a)).symm,(Nat.ne_of_gt (key_positive b)).symm]
    · rintro p _ q _ bad ⟨x,y⟩
      simp only [u,Bool.or_eq_true,beq_iff_eq] at x y
      rcases x with x | x <;> rcases y with y | y
      · have zero : rejects f p q = false := by simp [key_injective x,key_injective y,rejects]
        rw [zero] at bad
        contradiction
      · exact Bool.false_ne_true (compatible.symm.trans (key_injective x ▸ key_injective y ▸ bad))
      · have swapped := rejects_symm f b a
        exact Bool.false_ne_true (compatible.symm.trans (swapped.symm.trans (key_injective x ▸ key_injective y ▸ bad)))
      · have zero : rejects f p q = false := by simp [key_injective x,key_injective y,rejects]
        rw [zero] at bad
        contradiction
    · simp [Fits,u]

private theorem rows_nonempty {f : CNF Nat} {d : Domain} (hd : d ∈ rows f) : d.1 ≠ [] := by
  rcases List.mem_cons.mp hd with rfl | rest
  · simp [pivot,privateVals]
  rcases List.mem_append.mp rest with anchor | outside
  · simp only [anchorRows,List.mem_cons,List.not_mem_nil,or_false] at anchor
    rcases anchor with rfl | rfl | rfl <;> simp
  · obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp outside
    simp [variableRow]

theorem rows_indexed (f : CNF Nat) : ((rows f).map Prod.fst).zipIdx = rows f := by
  let names := f.vars.dedup
  have outside : ((exterior f).map Prod.fst).zipIdx 4 = exterior f := by
    let menu := fun v : Nat => [(v,false),(v,true)]
    have known : (exterior f).map Prod.fst = names.map menu := by
      simp only [exterior,sites,List.map_map,Function.comp_def,variableRow]
      change (names.zipIdx).map (menu ∘ Prod.fst) = names.map menu
      rw [← List.map_map,List.zipIdx_map_fst]
    rw [known,List.zipIdx_map]
    apply List.ext_getElem
    · simp [exterior,sites,names]
    · intro i h₁ h₂
      simp [exterior,sites,names,menu,variableRow,Nat.add_comm]
  change (((pivot f :: (anchorRows ++ exterior f)).map Prod.fst).zipIdx) = _
  simpa [rows,anchorRows,List.zipIdx_cons',pivot,privateVals] using congrArg
    (fun tail => pivot f :: anchorRows ++ tail) outside

private theorem distinct_row_ids (f : CNF Nat) : ((rows f).map Prod.snd).Nodup := by
  nth_rw 1 [← rows_indexed f]
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

private theorem compiled_eq (f : CNF Nat) : compiled f = (rows f).map (fun r => AffineHallDemands.positiveDemand (demandRow r)) := by
  have one (r : Domain) : DemandRadius.compileRow (shared f) (demandRow r) =
      [AffineHallDemands.positiveDemand (demandRow r)] := by
    rw [DemandRadius.compileRow,demand_not_ready]
    rfl
  have same : ∀ r ∈ rows f, DemandRadius.compileRow (shared f) (demandRow r) =
      [AffineHallDemands.positiveDemand (demandRow r)] := fun r _ => one r
  change ((((rows f).map demandRow).flatMap (DemandRadius.compileRow (shared f))).dedup) = _
  rw [List.flatMap_map]
  have eqMap : (rows f).flatMap (fun r => DemandRadius.compileRow (shared f) (demandRow r)) =
      (rows f).map (fun r => AffineHallDemands.positiveDemand (demandRow r)) := by
    rw [List.flatMap_congr (fun r hr => same r hr)]
    generalize rows f = ds
    induction ds with
    | nil => rfl
    | cons r rest ih => simp [ih]
  rw [eqMap]
  apply List.dedup_eq_self.mpr
  have distinct : (rows f).Nodup := (distinct_row_ids f).of_map _
  apply distinct.map_on
  intro r hr s hs eq
  change (0,true) :: (0,true) :: (rowVars r).map (·,true) =
    (0,true) :: (0,true) :: (rowVars s).map (·,true) at eq
  have eqVars : (rowVars r).map (·,true) = (rowVars s).map (·,true) := (List.cons.inj (List.cons.inj eq).2).2
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (rows_nonempty hr)
  have onLeft : (key (offer r l),true) ∈ (rowVars r).map (·,true) :=
    List.mem_map_of_mem (List.mem_map_of_mem hl)
  rw [eqVars] at onLeft
  obtain ⟨name,hname,eqName⟩ := List.mem_map.mp onLeft
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hname
  have eqId : s.2 = r.2 := congrArg Prod.fst (key_injective (congrArg Prod.fst eqName))
  exact (ChoicePair.eq_of_id (distinct_row_ids f) hs hr eqId).symm

theorem compiled_wide {f : CNF Nat} {r : Clause Nat} (hr : r ∈ compiled f) : 2 < r.length := by
  rw [compiled_eq] at hr
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
  have nonempty : 0 < d.1.length := List.length_pos_of_ne_nil (rows_nonempty hd)
  simp [AffineHallDemands.positiveDemand,demandRow,rowVars]
  omega

theorem remaining_eq (f : CNF Nat) : ChoicePath.remaining (compiled f) = compiled f := by
  exact List.filter_eq_self.mpr (fun r hr => decide_eq_true (compiled_wide hr))

theorem binary_core_empty (f : CNF Nat) : BinaryAffine.binaryCore (compiled f) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr found
  exact Nat.not_le.mpr (compiled_wide hr) (of_decide_eq_true found)

attribute [local irreducible] DemandRadius.names BinaryAffine.summary

private theorem row_scope {f : CNF Nat} {r : Domain} (hr : r ∈ rows f) {l : Lit}
    (hl : l ∈ AffineHallDemands.positiveDemand (demandRow r)) :
    Unate.flip l ∈ DemandRadius.names (job f) := by
  have seen : AffineHallDemands.positiveDemand (demandRow r) ∈ compiled f := by
    rw [compiled_eq]
    exact List.mem_map_of_mem hr
  exact DemandRadius.rows_scoped (job f) (shared f) _ seen l hl

private theorem dummy_dropped (f : CNF Nat) : ChoiceLeaf.feasible (shared f) (0,true) = false := by
  have live : pivot f ∈ rows f := List.mem_cons_self
  have scope := row_scope live (l := (0,true)) List.mem_cons_self
  have checked := ChoiceLeaf.feasible_iff (base := base f) (names := DemandRadius.names (job f))
    (fun _ hr => base_binary hr) scope
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨u,baseOK,fit⟩ := checked.mp yes
  exact Bool.false_ne_true (((base_eval f u).mp baseOK).1.symm.trans (fit (0,true) (by simp)))

private theorem real_feasible {f : CNF Nat} {r : Domain} (hr : r ∈ rows f) {l : Lit} (hl : l ∈ r.1) :
    ChoiceLeaf.feasible (shared f) (key (offer r l),true) = true := by
  let a := offer r l
  have scope : Unate.flip (key a,true) ∈ DemandRadius.names (job f) := row_scope hr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem hl))))
  apply (ChoiceLeaf.feasible_iff (base := base f) (names := DemandRadius.names (job f))
    (fun _ seen => base_binary seen) scope).mpr
  obtain ⟨u,yes,fit⟩ := (base_pins f a a (ChoicePair.offer_mem hr hl) (ChoicePair.offer_mem hr hl)).mpr
    (by simp [rejects])
  exact ⟨u,yes,fun k hk => fit k (List.mem_cons_of_mem _ hk)⟩

theorem trim_compiled_eq (f : CNF Nat) : ChoiceLeaf.trim (shared f) (compiled f) =
    (rows f).map (fun r => (liftDomain r).1) := by
  rw [compiled_eq]
  unfold ChoiceLeaf.trim
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply,AffineHallDemands.positiveDemand,demandRow,rowVars,List.map_cons,List.map_map,liftDomain]
  simp only [List.filter_cons,dummy_dropped,Bool.false_eq_true,ite_false]
  exact List.filter_eq_self.mpr (fun l used => by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact real_feasible hr hv)

theorem initial_rows (f : CNF Nat) : (initial f).1 = (rows f).map liftDomain := by
  simp only [initial,ChoicePair.start]
  rw [remaining_eq,trim_compiled_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have eq := congrArg (fun ds : List Domain => ds[i]?) (rows_indexed f)
    have here : i < (rows f).length := by simpa using hj
    have id : ((rows f)[i]).2 = i := by
      simp [List.getElem?_eq_getElem here] at eq
      exact congrArg Prod.snd eq.symm
    simp [liftDomain,id]

private theorem offer_scope {f : CNF Nat} {a : Choice} (ha : a ∈ options (rows f)) :
    Unate.flip (liftOffer a).2 ∈ DemandRadius.names (job f) := by
  obtain ⟨d,hd,present⟩ := List.mem_flatMap.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp present
  exact row_scope hd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem hv))))

theorem allowed_initial {f : CNF Nat} {a b : Choice} (ha : a ∈ options (rows f)) (hb : b ∈ options (rows f)) :
    allowed (initial f).2 (liftOffer a) (liftOffer b) = true ↔ rejects f a b = false := by
  have rel : (initial f).2 = ChoicePair.initialRelation (shared f) (options ((initial f).1)) := by
    simp only [initial,ChoicePair.start]
  rw [rel,ChoicePair.allowed_initialized,initial_rows,options_lift]
  have inA := List.mem_map_of_mem (f := liftOffer) ha
  have inB := List.mem_map_of_mem (f := liftOffer) hb
  simp only [inA,inB,true_and]
  exact (ChoiceLeaf.compatible_iff (base := base f) (names := DemandRadius.names (job f))
    (fun _ seen => base_binary seen) (offer_scope ha) (offer_scope hb)).trans
    (base_pins f a b ha hb)

attribute [local irreducible] DemandRadius.rows BinaryAffine.binaryCore in
theorem at_residual_call (f : CNF Nat) (solve : DemandRadius.Functional.ResidualSolver) :
    DemandRadius.Functional.applyResidual solve (job f) (shared f) =
      solve (shared f) (compiled f) := by
  unfold DemandRadius.Functional.applyResidual
  change solve (BinaryAffine.summary (base f ++ BinaryAffine.binaryCore (compiled f)) (DemandRadius.names (job f)))
    (ChoicePath.remaining (compiled f)) = _
  rw [binary_core_empty,List.append_nil,remaining_eq]
  rfl

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry
