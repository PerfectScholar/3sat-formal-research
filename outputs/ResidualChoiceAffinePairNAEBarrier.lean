import ResidualChoiceAffinePairCertificateFixedPoint
import ResidualHornPairAllDepthBarrier
import ResidualNAEAnchoredSpan

/-! Trace a narrow affine certificate back to a bounded set of NAE edges. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.NAEBarrier

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE
open scoped BigOperators

abbrev Assignment := Nat → Bool

def Matches (f : CNF Nat) (edges : Hypergraph) : Prop :=
  ∀ r ∈ f, ∃ e ∈ edges, ∃ b, r.Perm (NAE.row e b)

theorem matches_encode (edges : Hypergraph) : Matches (NAE.encode edges) edges := by
  intro r used
  obtain ⟨e,he,b,rfl⟩ := mem_encode.mp used
  exact ⟨e,he,b,List.Perm.refl _⟩

private def Traced (edges : Hypergraph) (domain : Finset Nat)
    (known : Assignment → Prop) (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∃ e ∈ edges, ∃ b : Bool,
    (∀ v ∈ e, v ∉ domain → (v,b) ∈ r) ∧
    (∀ l ∈ r, l.1 ∈ e) ∧
    ∀ a, known a → Mixed e a → r.eval a = true

private theorem traced_source {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (domain : Finset Nat) (known : Assignment → Prop) : Traced edges domain known f := by
  intro r hr
  obtain ⟨e,he,b,perm⟩ := shape r hr
  refine ⟨e,he,b,?_,?_,?_⟩
  · intro v hv _
    exact perm.mem_iff.mpr (mem_row.mpr ⟨hv,rfl⟩)
  · rintro ⟨v,sign⟩ hl
    exact (mem_row.mp (perm.mem_iff.mp hl)).1
  · rintro a _ ⟨u,hu,v,hv,yes,no⟩
    cases b
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),perm.mem_iff.mpr (mem_row.mpr ⟨hv,rfl⟩),no⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(u,true),perm.mem_iff.mpr (mem_row.mpr ⟨hu,rfl⟩),yes⟩

private theorem traced_restrict {edges : Hypergraph} {domain : Finset Nat}
    {known : Assignment → Prop} {f : CNF Nat} (source : Traced edges domain known f)
    (l : Literal Nat) (inside : l.1 ∈ domain) (agrees : ∀ a, known a → a l.1 = l.2) :
    Traced edges domain known (f.restrict l.1 l.2) := by
  intro r hr
  obtain ⟨q,hq,miss,rfl⟩ := CNF.mem_restrict.mp hr
  obtain ⟨e,he,b,outside,scope,faithful⟩ := source q hq
  refine ⟨e,he,b,?_,fun x hx => scope x (List.mem_filter.mp hx).1,?_⟩
  · intro v hv off
    have different : (v,b) ≠ (l.1,!l.2) := by
      intro eq
      have name : v = l.1 := congrArg Prod.fst eq
      exact off (name.symm ▸ inside)
    exact List.mem_filter.mpr ⟨outside v hv off,decide_eq_true different⟩
  · intro a ha color
    have sat := faithful a ha color
    have same : Clause.eval a (q.filter (· ≠ (l.1,!l.2))) = q.eval a := by
      have trial := Clause.eval_filter_ne_neg a miss
      rw [Function.update_eq_self_iff.mpr (agrees a ha).symm] at trial
      exact trial
    exact same.trans sat

private theorem traced_restrictList {edges : Hypergraph} {domain : Finset Nat}
    {known : Assignment → Prop} {f : CNF Nat} (source : Traced edges domain known f)
    (pins : List (Literal Nat)) (placed : ∀ l ∈ pins, l.1 ∈ domain ∧ ∀ a, known a → a l.1 = l.2) :
    Traced edges domain known (f.restrictList pins) := by
  induction pins generalizing f with
  | nil => exact source
  | cons l tail ih =>
    obtain ⟨inside,value⟩ := placed l List.mem_cons_self
    exact ih (traced_restrict source l inside value) (fun x hx => placed x (List.mem_cons_of_mem _ hx))

private theorem traced_unit {edges : Hypergraph} {domain : Finset Nat}
    {known : Assignment → Prop} {f : CNF Nat}
    (closed : Closed edges domain) (colors : ∀ a, known a → Coloring (Internal edges domain) a)
    (source : Traced edges domain known f) {l : Literal Nat} (used : [l] ∈ f) :
    l.1 ∈ domain ∧ ∀ a, known a → a l.1 = l.2 := by
  obtain ⟨e,he,b,preserved,scope,faithful⟩ := source [l] used
  have count : (e \ domain).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have eq (x : Nat) (hx : x ∈ e \ domain) : x = l.1 := by
      obtain ⟨edge,out⟩ := Finset.mem_sdiff.mp hx
      exact congrArg Prod.fst (List.mem_singleton.mp (preserved x edge out))
    exact (eq u hu).trans (eq v hv).symm
  have all : e ⊆ domain := by
    intro v hv
    by_contra missing
    have pos := Finset.card_pos.mpr (show (e \ domain).Nonempty from ⟨v,Finset.mem_sdiff.mpr ⟨hv,missing⟩⟩)
    exact closed e he (by omega)
  refine ⟨all (scope l List.mem_cons_self),fun a ha => ?_⟩
  have eval := faithful a ha (colors a ha e (Finset.mem_filter.mpr ⟨he,all⟩))
  simpa [Clause.eval_cons,Literal.eval] using eval

private theorem traced_units {edges : Hypergraph} {domain : Finset Nat} {known : Assignment → Prop}
    (closed : Closed edges domain) (colors : ∀ a, known a → Coloring (Internal edges domain) a)
    {f : CNF Nat} (source : Traced edges domain known f) :
    Traced edges domain known f.unitPropagate := by
  suffices aux : ∀ fuel (g : CNF Nat), Traced edges domain known g →
      Traced edges domain known (CNF.unitPropagateWithTrailAux fuel g).2 from aux _ f source
  intro fuel
  induction fuel with
  | zero => exact fun _ traced => traced
  | succ n ih =>
    intro g traced
    unfold CNF.unitPropagateWithTrailAux
    split
    · exact traced
    · rename_i l found
      obtain ⟨inside,agrees⟩ := traced_unit closed colors traced (CNF.mem_of_findUnit?_eq_some found)
      exact ih _ (traced_restrict traced l inside agrees)

private def Supported (edges : Hypergraph) (known : Assignment → Prop)
    (cap : Nat) (r : Clause Nat) : Prop :=
  ∃ use : Hypergraph, use ⊆ edges ∧ use.card ≤ cap ∧
    ∀ a, known a → Coloring use a → r.eval a = true

private theorem supported_strengthen {edges : Hypergraph} {domain : Finset Nat} {known : Assignment → Prop}
    {f : CNF Nat} (source : Traced edges domain known f) (r : Clause Nat)
    (used : r ∈ NarrowAffine.strengthen f) : Supported edges known 2 r := by
  rcases List.mem_append.mp used with raw | learned
  · obtain ⟨e,he,_,_,_,eval⟩ := source r raw
    exact ⟨{e},Finset.singleton_subset_iff.mpr he,by simp,fun a ha color => eval a ha (color e (by simp))⟩
  · obtain ⟨p,hp,q,hq,fromPair⟩ := NarrowAffine.narrow_mem.mp learned
    obtain ⟨_,l,_,_,rfl⟩ := NarrowAffine.pairRows_mem.mp fromPair
    obtain ⟨e,he,_,_,_,left⟩ := source p hp
    obtain ⟨j,hj,_,_,_,right⟩ := source q hq
    refine ⟨{e,j},?_,?_,?_⟩
    · simp [Finset.insert_subset_iff,he,hj]
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · intro a ha color
      exact NarrowAffine.resolve_sound l (left a ha (color e (by simp))) (right a ha (color j (by simp)))

private theorem supported_cover {edges : Hypergraph} {known : Assignment → Prop} {g : CNF Nat}
    (source : ∀ r ∈ g, Supported edges known 2 r) (q : Clause Nat)
    (covered : AffineCertificate.covers g q = true) : Supported edges known 2 q := by
  obtain ⟨r,hr,sub⟩ := List.any_eq_true.mp covered
  obtain ⟨use,inEdges,small,eval⟩ := source r hr
  refine ⟨use,inEdges,small,fun a ha color => ?_⟩
  obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp (eval a ha color)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl),value⟩

private theorem supported_formula {edges : Hypergraph} {known : Assignment → Prop}
    (rows : CNF Nat) (all : ∀ r ∈ rows, Supported edges known 2 r) :
    ∃ use : Hypergraph, use ⊆ edges ∧ use.card ≤ 2*rows.length ∧
      ∀ a, known a → Coloring use a → rows.eval a = true := by
  induction rows with
  | nil => exact ⟨∅,Finset.empty_subset _,by simp,fun _ _ _ => rfl⟩
  | cons r tail ih =>
    obtain ⟨one,sub₁,bound₁,head⟩ := all r List.mem_cons_self
    obtain ⟨rest,sub₂,bound₂,rec⟩ := ih (fun q hq => all q (List.mem_cons_of_mem _ hq))
    refine ⟨one ∪ rest,Finset.union_subset sub₁ sub₂,?_,?_⟩
    · have union := Finset.card_union_le one rest
      simp only [List.length_cons]
      omega
    · intro a ha color
      exact (Bool.and_eq_true _ _).mpr ⟨head a ha (fun e he => color e (Finset.mem_union_left _ he)),
        rec a ha (fun e he => color e (Finset.mem_union_right _ he))⟩

private theorem supported_gate {edges : Hypergraph} {known : Assignment → Prop} {g : CNF Nat}
    (source : ∀ r ∈ g, Supported edges known 2 r) {e : AffineEquation Nat}
    (offered : e ∈ AffineCertificate.extract g) :
    ∃ use : Hypergraph, use ⊆ edges ∧ use.card ≤ 8 ∧
      ∀ a, known a → Coloring use a → e.Holds a := by
  obtain ⟨r,listed,rfl⟩ := List.mem_map.mp offered
  let gate := AffineCertificate.gateAt r
  have pass := (Bool.and_eq_true _ _).mp (List.mem_filter.mp listed).2
  obtain ⟨use,sub,bound,eval⟩ := supported_formula (AffineCertificate.rows gate) (fun q hq =>
    supported_cover source q (List.all_eq_true.mp pass.2 q hq))
  have four : (AffineCertificate.rows gate).length = 4 := by rcases gate with ⟨x,y,z,b⟩; rfl
  rw [four] at bound
  exact ⟨use,sub,bound,fun a ha color => (AffineCertificate.rows_equation a gate).mp (eval a ha color)⟩


/-- Zero, one or two supplied pin values cannot expose an inconsistent affine system. -/
theorem refutes_none_with_pins {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) (expand : LargeUnions edges 10)
    (pins : List (Literal Nat)) (seed : Finset Nat) (wanted : Assignment) (small : seed.card ≤ 2)
    (placed : ∀ l ∈ pins, l.1 ∈ seed ∧ wanted l.1 = l.2) :
    AffinePhaseClosure.refutes (f.restrictList pins) = false := by
  classical
  have two : LargeUnions edges 2 := fun t sub live count => expand t sub live (count.trans (by decide))
  obtain ⟨domain,hull⟩ := has_hull uniform two small
  let core := Internal edges domain
  have inEdges : core ⊆ edges := Finset.filter_subset ..
  have cap : core.card ≤ 2 := internal_bound uniform two small hull
  obtain ⟨target,agreement,consistent⟩ := exists_anchored_assignment uniform two (by decide) seed small wanted
  let known (a : Assignment) := Agrees seed target a ∧ Coloring core a
  have pinCert : ∀ l ∈ pins, l.1 ∈ domain ∧ ∀ a, known a → a l.1 = l.2 := by
    intro l used
    obtain ⟨inside,value⟩ := placed l used
    exact ⟨hull.includes inside,fun a h => ((h.1 _ inside).trans (agreement _ inside)).trans value⟩
  let g := (f.restrictList pins).unitPropagate
  have origin : Traced edges domain known g :=
    traced_units hull.closed (fun _ h => h.2)
      (traced_restrictList (traced_source shape domain known) pins pinCert)
  have anyPatchModel (patch : Hypergraph) (sub : patch ⊆ edges) (bounded : patch.card ≤ 10) :
      ∃ a, Agrees seed target a ∧ Coloring patch a := by
    apply extend_coloring patch seed target (fun e he => uniform e (sub he))
      (fun t ht live count => expand t (ht.trans sub) live (count.trans bounded)) _
      (Or.inl (small.trans (by decide)))
    intro e he eq
    have lower := Finset.card_le_card eq
    rw [uniform e (sub he)] at lower
    omega
  have noEmpty : [] ∉ g := by
    intro empty
    obtain ⟨one,sub,count,eval⟩ := supported_strengthen origin []
      (List.mem_append_left _ empty)
    let patch := one ∪ core
    have bounded : patch.card ≤ 10 := (Finset.card_union_le _ _).trans
      ((Nat.add_le_add count cap).trans (by decide))
    obtain ⟨a,agrees,model⟩ := anyPatchModel patch (Finset.union_subset sub inEdges) bounded
    have yes := eval a ⟨agrees,fun e he => model e (Finset.mem_union_right _ he)⟩
      (fun e he => model e (Finset.mem_union_left _ he))
    simp at yes
  have solution : (AffineCertificate.extract (NarrowAffine.strengthen g)).Holds target := by
    intro e offered
    obtain ⟨use,sub,count,implies⟩ := supported_gate (supported_strengthen origin) offered
    let patch := use ∪ core
    have patchSub : patch ⊆ edges := Finset.union_subset sub inEdges
    have patchCap : patch.card ≤ 10 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add count cap)
    apply spans_anchored_slice (P := fun a => e.Holds a)
      (fun q hq => uniform q (patchSub hq))
      (fun t ht live count => expand t (ht.trans patchSub) live (count.trans patchCap)) seed target small
    · exact fun q hq => consistent q (anchoredEdges_mono patchSub hq)
    · intro a b c A B C
      unfold AffineEquation.Holds at A B C ⊢
      rw [List.sum_map_add,List.sum_map_add,A,B,C]
      cases e.rhs <;> decide
    · exact fun a agrees model => implies a
        ⟨agrees,fun q hq => model q (Finset.mem_union_right _ hq)⟩
        (fun q hq => model q (Finset.mem_union_left _ hq))
  have emptyTest : Probe.emptyRow g = false :=
    Bool.eq_false_iff.mpr (fun yes => noEmpty ((Probe.emptyRow_iff g).mp yes))
  have affineTest : XORSAT.solve (AffineCertificate.extract (NarrowAffine.strengthen g)) = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨target,solution⟩
  change (Probe.emptyRow g || !(XORSAT.solve (AffineCertificate.extract (NarrowAffine.strengthen g)))) = false
  simp [emptyTest,affineTest]


private theorem none_root {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) (expand : LargeUnions edges 10) :
    AffinePhaseClosure.refutes f = false :=
  refutes_none_with_pins shape uniform expand [] ∅ (fun _ => false) (by simp) (by simp)

private theorem none_single {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) (expand : LargeUnions edges 10) (l : Literal Nat) :
    AffinePhaseClosure.failed f l = false := by
  have no := refutes_none_with_pins shape uniform expand [l] {l.1} (fun _ => l.2) (by simp)
    (by simp : ∀ k ∈ [l], k.1 ∈ ({l.1} : Finset Nat) ∧ l.2 = k.2)
  simpa only [CNF.restrictList_cons,CNF.restrictList_nil,AffinePhaseClosure.failed,
    AffinePhaseClosure.cofactor] using no

private theorem none_pair {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) (expand : LargeUnions edges 10)
    (l m : Literal Nat) (different : l.1 ≠ m.1) :
    AffinePhaseClosure.failed (AffinePhaseClosure.cofactor f l) m = false := by
  let target (v : Nat) := if v = l.1 then l.2 else m.2
  have no := refutes_none_with_pins shape uniform expand [l,m] {l.1,m.1} target
    (DistinctSupports.card_pair _ _) (by
      intro k hk
      rcases (show k = l ∨ k = m by simpa using hk) with rfl | rfl
      · simp [target]
      · simp [target,Ne.symm different])
  simpa only [CNF.restrictList_cons,CNF.restrictList_nil,AffinePhaseClosure.failed,
    AffinePhaseClosure.cofactor] using no

private theorem matches_width {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) : ∀ r ∈ f, r.length = 3 := by
  intro r hr
  obtain ⟨e,he,b,perm⟩ := shape r hr
  rw [perm.length_eq,NAE.row,List.length_map,Finset.length_toList,uniform e he]

private theorem binary_empty {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) :
    BinaryAffine.binaryCore f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r used
  simp [width r used]

theorem edge_empty {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) :
    SemanticSupport.BinaryQuotient.edges f = [] := by
  have empty : SemanticSupport.SignedSaturation.smallRows f = [] := binary_empty width
  simp [SemanticSupport.BinaryQuotient.edges,SemanticSupport.BinaryQuotient.background,
    CommonQuotient.plan,CommonQuotient.active,Component.union,empty,CNF.distinctVars,CNF.vars,selectDistinct]

private theorem empty_relative {v : Nat} {m : ParityReach.Mark}
    (mark : m ∈ HornPair.relative [] v) : m = (v,false) := by
  have reach := HornPair.relative_iff.mp mark
  cases reach with
  | start used => exact List.mem_singleton.mp used
  | step _ link =>
    have edge := (ParityReach.adjacent_iff ..).mp link
    simp at edge

theorem assignmentAt_nil (f : CNF Nat) (v : Nat) : HornPair.assignmentAt f [] v = (v,false) := by
  let ms := HornPair.relative [] v
  have selected : (HornPair.pick ms f.distinctVars).getD v = v := by
    cases pick : HornPair.pick ms f.distinctVars with
    | none => rfl
    | some u =>
      have cover := List.find?_some (p := HornPair.covered ms) pick
      rcases (Bool.or_eq_true _ _).mp cover with no | yes
      · exact congrArg Prod.fst (empty_relative (List.contains_iff_mem.mp no))
      · exact congrArg Prod.fst (empty_relative (List.contains_iff_mem.mp yes))
  have forward : ms.contains (v,true) = false := by
    apply Bool.eq_false_iff.mpr
    intro member
    have impossible := congrArg Prod.snd (empty_relative (List.contains_iff_mem.mp member))
    contradiction
  change ((HornPair.pick ms f.distinctVars).getD v, ms.contains ((HornPair.pick ms f.distinctVars).getD v,true)) = _
  rw [selected,forward]

private theorem prepare_eq_dedup {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) : SemanticSupport.BinaryQuotient.prepare f = f.dedup := by
  have rename : SignedPropagationSubstitution.rename (HornPair.assignmentAt f []) = id := by
    funext l
    simp [SignedPropagationSubstitution.rename,assignmentAt_nil,SignedPropagationSubstitution.signedValue]
  have noTaut : ∀ r ∈ f, !SignedPropagationSubstitution.tautology r = true := by
    intro r used
    obtain ⟨e,_,b,perm⟩ := shape r used
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro taut
    obtain ⟨⟨v,s⟩,one,two⟩ := List.any_eq_true.mp taut
    have first := (mem_row.mp (perm.mem_iff.mp one)).2
    have second := (mem_row.mp (perm.mem_iff.mp (List.contains_iff_mem.mp two))).2
    change (!s) = b at second
    cases s <;> simp_all
  have quotient : HornPair.quotientWith f [] = f := by
    simpa [HornPair.quotientWith,SignedPropagationSubstitution.rewrite,rename] using
      (List.filter_eq_self.mpr noTaut)
  have clean : HornPair.clean f = f := by
    unfold HornPair.clean
    have each : ∀ r ∈ f, r.dedup = id r := by
      intro r used
      obtain ⟨e,_,b,perm⟩ := shape r used
      apply List.dedup_eq_self.mpr
      apply perm.nodup_iff.mpr
      exact (Finset.nodup_toList e).map (fun _ _ eq => congrArg Prod.fst eq)
    simpa using (List.map_congr_left each : f.map List.dedup = f.map id)
  simp [SemanticSupport.BinaryQuotient.prepare,SemanticSupport.BinaryQuotient.contract,
    edge_empty (matches_width shape uniform),quotient,clean]

theorem fixed_of_empty_learning {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) (unique : f.Nodup)
    (base : AffinePhaseClosure.refutes f = false) (single : AffinePhaseClosure.findFailed f = none)
    (pair : AffinePairClosure.learned f = []) :
    halted f = false ∧ advance f = f := by
  have binary : AffinePairClosure.binaryReject f = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (AffinePairClosure.binaryReject_exact f).mp yes
      ⟨fun _ => false,by simp [binary_empty (matches_width shape uniform)]⟩
  have live : halted f = false := by simp [halted,base,binary]
  refine ⟨live,(fixed_live_iff live).mpr ⟨single,by rw [pair]; exact List.nil_subset _,?_⟩⟩
  · simp [prepare_eq_dedup shape uniform,List.dedup_eq_self.mpr unique]

theorem misses_at_fixed_point {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) (expand : LargeUnions edges 10) (unique : f.Nodup) :
    halted f = false ∧ advance f = f := by
  apply fixed_of_empty_learning shape uniform unique (none_root shape uniform expand)
  · exact List.find?_eq_none.mpr (fun l _ => by simp [none_single shape uniform expand l])
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨l,_,m,_,lt,failed,_⟩ := AffinePairClosure.learned_exact.mp used
    simp [none_pair shape uniform expand l m (Nat.ne_of_lt lt)] at failed

theorem misses {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) (expand : LargeUnions edges 10) :
    AffinePairSaturation.reject f = false := by
  have rep : Matches f.dedup edges := fun r hr => shape r (List.mem_dedup.mp hr)
  obtain ⟨live,fixed⟩ := misses_at_fixed_point rep uniform expand (List.nodup_dedup _)
  rw [AffinePairSaturation.reject,close_iterate,Function.iterate_fixed fixed]
  exact live

theorem no_short_derivation {edges : Hypergraph} {f : CNF Nat} (shape : Matches f edges)
    (uniform : ThreeUniform edges) (expand : LargeUnions edges 10) :
    ¬ UnitReplay.Derivation f := by
  intro proof
  have hit := proof.reject
  simp [misses shape uniform expand] at hit

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.NAEBarrier
