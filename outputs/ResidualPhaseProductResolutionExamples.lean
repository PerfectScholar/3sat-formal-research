import ResidualPhaseProductResolutionDecision

namespace CanonicalResidual.ProjectionWidth.ProductResolution

open Cslib.Logic.PL
open ProductZone (Entry Board formula chooseAnswer)
open ProductPlan (Table)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private def row : Clause Nat := [(1,true),(2,true),(3,true)]
private def shortRows : CNF Nat :=
  [row,[(1,true),(2,true),(3,false)],[(1,true),(2,false),(3,true)],
   [(1,true),(2,false),(3,false)],[(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)]]

private def block : Entry := ([1,2,3,0],([],shortRows))
private def root : Key := (block,[(0,true)])
private def child (b : Bool) : Key := (block,[(1,b),(0,true)])

private theorem force_root (a : Nat → Bool) (h : (formula block).eval a = true) : a 0 = true := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp_all [formula,block,shortRows,row,CNF.eval_cons,Clause.eval_cons,Literal.eval]

private theorem refute_implication {f g : CNF Nat} (shape : ∀ r ∈ f, r.length ≤ 2)
    (a : Nat → Bool) (ha : f.eval a = true) (bad : g.eval a = false) :
    JointPivot.implies (f,g) = false :=
  Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true
    (bad.symm.trans ((JointPivot.implies_spec f g shape).mp yes a ha)))

theorem untouched_positive_triple_keeps_probe_unknown (fs : CNF Nat)
    (present : ([(1,true),(2,true),(3,true)] : Clause Nat) ∈ fs) :
    SharedProduct.probe (([],fs),[(0,true)]) = none := by
  let q : SharedProduct.Check := (([],fs),[(0,true)])
  have shape := SharedProduct.pinned_binary (q := q) (by simp [q])
  have pin : SharedProduct.pinned q = [[(0,false)]] := rfl
  have easy : JointPivot.implies ([],[[(0,true)]]) = false :=
    refute_implication (by simp) (fun _ => false) (by decide +kernel) (by decide +kernel)
  have noWhole : JointPivot.implies (SharedProduct.pinned q,[row]) = false :=
    refute_implication shape (fun _ => false) (by rw [pin]; decide +kernel) (by decide +kernel)
  have noCut (l : Literal Nat) (hl : l ∈ row) :
      SharedProduct.cut (SharedProduct.pinned q) row l = false := by
    have small : ∀ t ∈ SharedProduct.pinned q ++ [[l]], t.length ≤ 2 := by
      intro t ht
      rcases List.mem_append.mp ht with old | unit
      · exact shape t old
      · cases List.mem_singleton.mp unit
        exact (show (1 : Nat) ≤ 2 by decide)
    apply refute_implication small (· == l.1)
    all_goals
      simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> (try rw [pin]) <;> decide +kernel
  have noFind : row.find? (SharedProduct.cut (SharedProduct.pinned q) row) = none :=
    List.find?_eq_none.mpr (fun l hl => by simp [noCut l hl])
  have kept : SharedProduct.shorten (SharedProduct.pinned q) row = [row] := by
    rw [SharedProduct.shorten,ite_eq_right (by simp [noWhole]),noFind]
    rfl
  have tooBig : ¬ SharedProduct.binary (SharedProduct.query q) = true := by
    intro check
    have live : row ∈ SharedProduct.query q := by
      change row ∈ SharedProduct.pinned q ++ SharedProduct.refineRows (SharedProduct.pinned q) fs
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨row,present,by rw [kept]; simp⟩
    exact (show ¬ row.length ≤ 2 by decide) ((SharedProduct.binary_spec _).mp check row live)
  change (if JointPivot.implies ([],[[(0,true)]]) then some true
    else SharedProduct.decideBinary (SharedProduct.query q)) = none
  rw [ite_eq_right (by simp [easy]),SharedProduct.decideBinary,ite_eq_right tooBig]

private theorem root_unknown : ProductPlan.trial root = none :=
  untouched_positive_triple_keeps_probe_unknown shortRows (by decide +kernel)

theorem width_of_forced_literal {c : CNF Nat} (shape : ∀ r ∈ c, r.length ≤ 2)
    {r : Clause Nat} (width : r.length ≤ 3) {l : Literal Nat} (used : l ∈ r)
    {b : Bool} (fixed : ∀ a, c.eval a = true → l.eval a = b) :
    ∀ s ∈ SharedProduct.shorten c r, s.length ≤ 2 := by
  intro s hs
  cases b with
  | true =>
    have whole : JointPivot.implies (c,[r]) = true := (JointPivot.implies_spec _ _ shape).mpr
      (fun a good => (CNF.eval_eq_true_iff ..).mpr (fun t ht => by
        cases List.mem_singleton.mp ht
        rcases l with ⟨v,b⟩
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,b),used,beq_iff_eq.mp (fixed a good)⟩))
    rw [SharedProduct.shorten,ite_eq_left whole] at hs
    exact (List.not_mem_nil hs).elim
  | false =>
    have shapeUnit : ∀ t ∈ c ++ [[l]], t.length ≤ 2 := by
      intro t ht
      rcases List.mem_append.mp ht with old | unit
      · exact shape t old
      · cases List.mem_singleton.mp unit
        exact (show (1 : Nat) ≤ 2 by decide)
    have cut : SharedProduct.cut c r l = true := (JointPivot.implies_spec _ _ shapeUnit).mpr (fun a good => by
      have yes := (CNF.eval_eq_true_iff ..).mp good [l] (List.mem_append_right _ List.mem_cons_self)
      have no := fixed a ((CNF.eval_eq_true_iff ..).mpr (fun t ht =>
        (CNF.eval_eq_true_iff ..).mp good t (List.mem_append_left _ ht)))
      simp [Clause.eval_cons,no] at yes)
    unfold SharedProduct.shorten at hs
    split at hs
    · exact (List.not_mem_nil hs).elim
    · cases chosen : r.find? (SharedProduct.cut c r) with
      | none => exact ((List.find?_eq_none.mp chosen) l used cut).elim
      | some l' =>
        have live := List.mem_of_find?_eq_some chosen
        have equal : SharedProduct.removeLiteral r l' = s := List.mem_singleton.mp (by simpa only
          [chosen,Option.map_some,Option.getD_some] using hs) |>.symm
        subst s
        have small : (SharedProduct.removeLiteral r l').length < r.length := by
          by_contra! no
          have sub : List.Sublist (SharedProduct.removeLiteral r l') r := List.filter_sublist
          have same := sub.eq_of_length_le no
          have stays : l' ∈ SharedProduct.removeLiteral r l' := same.symm ▸ live
          simp [SharedProduct.removeLiteral] at stays
        omega

private theorem child_true (b : Bool) : ProductPlan.trial (child b) = some true := by
  let q : SharedProduct.Check := (block.2,(child b).2)
  have shape := SharedProduct.pinned_binary (q := q) (by simp [q,block])
  have fixed (a : Nat → Bool) (ha : (SharedProduct.pinned q).eval a = true) : a 1 = !b := by
    have hp : (AffineCertificate.assumptions (child b).2).eval a = true := by
      simpa [SharedProduct.pinned,q,block] using ha
    have no := Unate.clause_failed.mp ((SharedProduct.assumptions_exact _ _).mp hp) (1,b)
      (by simp [child])
    cases val : a 1 <;> cases b <;> simp_all [Literal.eval]
  have h : ∀ t ∈ shortRows, t.length ≤ 3 ∧ ∃ l ∈ t, l.1 = 1 := by
    intro t ht
    have all : shortRows.all (fun x => decide (x.length ≤ 3) && x.any (fun l => l.1 == 1)) = true :=
      by decide +kernel
    have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all t ht)
    obtain ⟨l,hl,atOne⟩ := List.any_eq_true.mp pair.2
    exact ⟨of_decide_eq_true pair.1,l,hl,beq_iff_eq.mp atOne⟩
  have binary : SharedProduct.binary (SharedProduct.query q) = true := by
    apply (SharedProduct.binary_spec _).mpr
    intro r hr
    change r ∈ SharedProduct.pinned q ++ SharedProduct.refineRows (SharedProduct.pinned q) shortRows at hr
    rcases List.mem_append.mp hr with prior | reduced
    · exact shape r prior
    · obtain ⟨t,ht,hs⟩ := List.mem_flatMap.mp reduced
      obtain ⟨width,l,hl,loc⟩ := h t ht
      exact width_of_forced_literal shape width hl (b := ((!b) == l.2))
        (fun a ha => by simp only [Literal.eval,loc,fixed a ha]) r hs
  obtain ⟨v,done⟩ := Option.isSome_iff_exists.mp (SharedProduct.probe_total (q := q) (.inr binary))
  have yes : v = true := (SharedProduct.probe_exact (by simp [q,block]) done).mpr (fun a good => by
    have tf := force_root a good
    rw [Clause.eval_eq_true_iff]
    exact ⟨(0,true),by simp [q,child],tf⟩)
  exact yes ▸ done

private def weak : Clause Nat := [(0,true),(4,true),(5,true),(6,true)]
private def strong (b : Bool) : Clause Nat := [(0,true),(1,b),(4,true),(5,true)]
private def targets : CNF Nat := [weak,strong false,strong true]
private def es : Board := [block]
private def d : SharedProduct.Prepared := ([],shortRows,targets)

private theorem board_eq : ProductZone.board d = es := by
  let f := SharedProduct.short d
  let z := Component.zone f (Component.links f)
  have order : f.distinctVars = [1,2,3,0] := by decide +kernel
  have home : 1 ∈ f.distinctVars := by decide +kernel
  have every (v : Nat) (hv : v ∈ f.distinctVars) : v ∈ z 1 := by
    rw [order] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Component.zone_seed home
    · exact Component.zone_holds_row (f := f) (u := 1) (l := (1,true)) (m := (2,true))
        (r := row) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Component.zone_seed home)
    · exact Component.zone_holds_row (f := f) (u := 1) (l := (1,true)) (m := (3,true))
        (r := row) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Component.zone_seed home)
    · exact Component.zone_holds_row (f := f) (u := 1) (l := (1,false)) (m := (0,true))
        (r := [(0,true),(1,false),(2,true)])
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Component.zone_seed home)
  have all : z 1 = f.distinctVars := by
    unfold z Component.zone
    exact List.filter_eq_self.mpr (fun v hv => (List.mem_filter.mp (every v hv)).2)
  have same : f.distinctVars.map z = f.distinctVars.map (fun _ => f.distinctVars) := by
    apply List.map_congr_left
    intro v hv
    exact (Component.zone_eq_on_overlap (Component.zone_seed hv) (every v hv)).trans all
  change (f.distinctVars.map z).dedup.map (ProductZone.slice d) = es
  rw [same,order]
  decide +kernel

private theorem scheduled :
    ProductPlan.schedule es targets = [root,child false,child true] := by decide +kernel

private theorem direct_table :
    ProductPlan.solveKeys (ProductPlan.schedule es targets) =
      [(root,none),(child false,some true),(child true,some true)] := by
  rw [scheduled,ProductPlan.solveKeys]
  simp only [List.map_cons,List.map_nil,root_unknown,child_true]

private theorem via_table (ts : Table) (r : Clause Nat) (q : Key)
    (good : Unate.consistent r = true) (one : ProductPlan.requests es r = [q]) :
    ProductPlan.probe (es,ts) r = ProductPlan.reuse ts q := by
  unfold ProductPlan.probe ProductPlan.answers
  rw [ite_eq_left good]
  change chooseAnswer true ((ProductPlan.requests es r).map (ProductPlan.reuse ts)) = _
  rw [one,List.map_cons,List.map_nil]
  cases ProductPlan.reuse ts q with
  | none => rfl
  | some b => cases b <;> rfl

theorem complementary_refutations_resolve_unknown :
    ProductPlan.run d = none ∧ run d = some true := by
  let ts := ProductPlan.solveKeys (ProductPlan.schedule es targets)
  let u := candidates (ProductPlan.schedule es targets)
  have rootRequest (table : Table) : ProductPlan.probe (es,table) weak = ProductPlan.reuse table root :=
    via_table _ _ _ (by decide +kernel) (by decide +kernel)
  have childRequest (table : Table) (b : Bool) :
      ProductPlan.probe (es,table) (strong b) = ProductPlan.reuse table (child b) := by
    cases b <;> exact via_table _ _ _ (by decide +kernel) (by decide +kernel)
  have beforeRoot : ProductPlan.reuse ts root = none := by
    change ProductPlan.reuse (ProductPlan.solveKeys (ProductPlan.schedule es targets)) root = _
    rw [direct_table]
    decide +kernel
  have beforeChild (b : Bool) : ProductPlan.reuse ts (child b) = some true := by
    change ProductPlan.reuse (ProductPlan.solveKeys (ProductPlan.schedule es targets)) (child b) = _
    rw [direct_table]
    cases b <;> decide +kernel
  have includedChild (b : Bool) : child b ∈ closure u ts := by
    apply closure_contains_seed
    apply List.mem_filter.mpr
    constructor
    · apply in_candidates
      rw [scheduled]
      cases b <;> simp
    · exact List.any_eq_true.mpr ⟨(child b,some true),by
          change (child b,some true) ∈ ProductPlan.solveKeys (ProductPlan.schedule es targets)
          rw [direct_table]
          cases b <;> simp,by
        cases b <;> decide +kernel⟩
  have learned : root ∈ closure u ts := by
    apply closure_admits_split
    · apply in_candidates
      rw [scheduled]
      exact List.mem_cons_self
    · refine List.any_eq_true.mpr ⟨1,by decide +kernel,?_⟩
      exact Bool.and_eq_true_iff.mpr ⟨known_of_mem (includedChild false),known_of_mem (includedChild true)⟩
  have afterRoot : ProductPlan.reuse (addFacts u ts) root = some true :=
    ProductPlan.reuse_yes (new_fact learned) (fun _ h => h)
  have valid : ProductPlan.Certified ts := by
    change ProductPlan.Certified (ProductPlan.stage es targets).2
    rw [← board_eq]
    exact ProductPlan.stage_certified (d := d) (by simp [d]) targets
  have afterChild (b : Bool) : ProductPlan.reuse (addFacts u ts) (child b) = some true :=
    reuse_preserved valid (beforeChild b)
  constructor
  · unfold ProductPlan.run
    rw [board_eq]
    change chooseAnswer false (targets.map (ProductPlan.probe (es,ts))) = _
    unfold targets
    simp only [List.map_cons,List.map_nil,rootRequest,childRequest,beforeRoot,beforeChild]
    rfl
  · unfold run
    rw [board_eq]
    change chooseAnswer false (targets.map (ProductPlan.probe (es,addFacts u ts))) = _
    unfold targets
    simp only [List.map_cons,List.map_nil,rootRequest,childRequest,afterRoot,afterChild]
    rfl

theorem a_single_polarity_does_not_force_the_parent :
    let u := candidates [root,child false]
    let ts : Table := [(root,none),(child false,some true)]
    root ∉ closure u ts := by
  decide +kernel

private def middle (b : Bool) : Key := (block,[(2,b),(0,true)])
private def leaf (b c : Bool) : Key := (block,[(1,b),(2,c),(0,true)])
private def leaves : List Key := [leaf false false,leaf false true,leaf true false,leaf true true]
private def treeFacts : Table := leaves.map (fun q => (q,some true))

theorem two_rounds_can_be_necessary :
    let u := [root,middle false,middle true] ++ leaves
    ProductPlan.Certified treeFacts ∧
      root ∉ passes u (seed u treeFacts) ∧
      root ∈ passes u (passes u (seed u treeFacts)) := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro q b h
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp (show (q,some b) ∈ leaves.map _ from h)
  have same : k = q := congrArg Prod.fst eq
  have yes : true = b := Option.some.inj (congrArg Prod.snd eq)
  subst q
  subst b
  have source : k.1 = block ∧ (0,true) ∈ k.2 := by
    simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [leaf]
  refine ⟨fun _ ⟨a,ok,fail⟩ => ?_,fun _ => rfl⟩
  have sent := force_root a (by simpa only [source.1] using ok)
  have denied := Unate.clause_failed.mp fail (0,true) source.2
  simp [Literal.eval,sent] at denied

end CanonicalResidual.ProjectionWidth.ProductResolution

#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.complementary_refutations_resolve_unknown
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.a_single_polarity_does_not_force_the_parent
#print axioms CanonicalResidual.ProjectionWidth.ProductResolution.two_rounds_can_be_necessary
