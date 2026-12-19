import ResidualGuardedParityDelayedSyndromeNAEPairs
import ResidualGuardedParityDelayedSyndromeBudgetRoute

/-! The symbolic-table budget on blocks actually built by the CNF entry. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open AffineRows (Eqn Equations)
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Separator (component component_seed)

theorem encoded_link (f : CNF Nat) {e : Eqn} (used : e ∈ (encode f).1) :
    ∃ p ∈ f.zipIdx, ∃ l ∈ p.1, e = link p.2 l.1 := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp used
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  exact ⟨p,hp,l,hl,rfl⟩

private theorem encoded_link_mem (f : CNF Nat) {p : Clause Nat × Nat} (part : p ∈ f.zipIdx)
    {l : Literal Nat} (inside : l ∈ p.1) : link p.2 l.1 ∈ (encode f).1 :=
  List.mem_flatMap.mpr ⟨p,part,List.mem_map_of_mem inside⟩

private theorem named_master {f : CNF Nat} {p : Clause Nat × Nat} (part : p ∈ f.zipIdx)
    {l : Literal Nat} (inside : l ∈ p.1) : master l.1 ∈ (baseFactor f).1 :=
  List.mem_map_of_mem (List.mem_flatMap.mpr ⟨p.1,List.fst_mem_of_mem_zipIdx part,List.mem_map_of_mem inside⟩)

theorem every_link_claimed (f : CNF Nat) {v : Nat} (used : v ∈ XORSAT.labels (encode f).1) :
    v ∈ support (encode f).2 := by
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp used
  obtain ⟨p,hp,l,hl,rfl⟩ := encoded_link f he
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact mem_support.mpr ⟨baseFactor f,List.mem_cons_self,named_master hp hl⟩
  · exact mem_support.mpr ⟨clauseFactor p,List.mem_cons_of_mem _ (List.mem_map_of_mem hp),List.mem_map_of_mem hl⟩

private theorem link_not_local (f : CNF Nat) {e : Eqn} (he : e ∈ (encode f).1)
    {g : Factor} (hg : g ∈ (encode f).2) : fits e g = false := by
  obtain ⟨p,_,l,_,rfl⟩ := encoded_link f he
  apply Bool.eq_false_iff.mpr
  intro hit
  have kept := (fits_exact ..).mp hit
  rcases List.mem_cons.mp hg with rfl | clause
  · have inside : copy p.2 l.1 ∈ (baseFactor f).1 := kept (by simp [link])
    obtain ⟨v,_,equal⟩ := List.mem_map.mp inside
    change 2*v = 2*Nat.pair p.2 l.1+1 at equal
    omega
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp clause
    have inside : master l.1 ∈ (clauseFactor q).1 := kept (by simp [link])
    obtain ⟨r,_,equal⟩ := List.mem_map.mp inside
    change 2*Nat.pair q.2 r.1+1 = 2*l.1 at equal
    omega

theorem encode_prepare (f : CNF Nat) : prepare (encode f).1 (encode f).2 = encode f := by
  let pack := encode f
  have hidden : unclaimed pack.1 pack.2 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv kept
    have inside : (support pack.2).contains v = true := List.contains_iff_mem.mpr (every_link_claimed f hv)
    simp only [inside,Bool.not_true,Bool.false_eq_true] at kept
  have shared : sharedRows pack.1 pack.2 = pack.1 := by
    apply List.filter_eq_self.mpr
    intro e he
    have none : pack.2.any (fits e) = false := by
      apply Bool.eq_false_iff.mpr
      intro existsFit
      obtain ⟨g,hg,fit⟩ := List.any_eq_true.mp existsFit
      rw [link_not_local f he hg] at fit
      cases fit
    simp [none]
  have locals : localize pack.1 pack.2 = pack.2 := by
    unfold localize
    conv_rhs => rw [← List.map_id pack.2]
    apply List.map_congr_left
    intro g hg
    have none : localRows pack.1 g = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he hit
      rw [link_not_local f he hg] at hit
      cases hit
    simp [tighten,none]
  change prepare pack.1 pack.2 = pack
  simp only [prepare,projectFree,hidden,List.isEmpty_nil,ite_true,shared,locals]

private theorem each_factor_has_label (f : CNF Nat) (nonempty : 0 < f.length)
    (width : ∀ c ∈ f, c.length = 3) {g : Factor} (hg : g ∈ (encode f).2) : ∃ v, v ∈ g.1 := by
  rcases List.mem_cons.mp hg with rfl | clause
  · cases f with
    | nil => simp at nonempty
    | cons c tail =>
      have len := width c List.mem_cons_self
      cases c with
      | nil => simp at len
      | cons l rest => exact ⟨master l.1,by simp [baseFactor,symbols]⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp clause
    have len := width p.1 (List.fst_mem_of_mem_zipIdx hp)
    obtain ⟨l,hl⟩ : ∃ l, l ∈ p.1 := by
      cases c : p.1 with
      | nil => simp [c] at len
      | cons l rest => exact ⟨l,List.mem_cons_self⟩
    exact ⟨copy p.2 l.1,List.mem_map_of_mem hl⟩

theorem encode_dispatch (f : CNF Nat) (nonempty : 0 < f.length) (width : ∀ c ∈ f, c.length = 3)
    (check : Equations → Body → Bool) :
    Blocks.solveWith check (encode f).1 (encode f).2 = check (encode f).1 (encode f).2 := by
  let pack := encode f
  let key := Blocks.graph pack.1 pack.2
  have baseIn : baseFactor f ∈ pack.2 := List.mem_cons_self
  obtain ⟨seed,hseed⟩ := each_factor_has_label f nonempty width baseIn
  let S := component key ∅ seed
  have seedLive : seed ∈ CanonicalResidual.vars key := Blocks.graph_vertex (Blocks.graph_factor baseIn) hseed
  have picked : S ∈ Blocks.components pack.1 pack.2 := Finset.mem_image.mpr ⟨seed,seedLive,rfl⟩
  have listed := (Blocks.componentList_exact ..).mpr picked
  have baseScope : ∀ v ∈ (baseFactor f).1, v ∈ S :=
    Blocks.edge_within picked (Blocks.graph_factor baseIn)
      ((Blocks.meets_exact ..).mpr ⟨seed,hseed,component_seed ..⟩)
  have rowScope (e : Eqn) (he : e ∈ pack.1) : ∀ v ∈ e.vars, v ∈ S := by
    obtain ⟨p,hp,l,hl,rfl⟩ := encoded_link f he
    refine Blocks.edge_within picked (Blocks.graph_row he) ((Blocks.meets_exact ..).mpr ⟨master l.1,?_,?_⟩)
    · simp [link]
    · exact baseScope _ (named_master hp hl)
  have factorScope (g : Factor) (hg : g ∈ pack.2) : ∀ v ∈ g.1, v ∈ S := by
    rcases List.mem_cons.mp hg with rfl | clause
    · exact baseScope
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp clause
      intro v hv
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
      exact rowScope _ (encoded_link_mem f hp hl) _ (by simp [link])
  have total (v : Nat) (seen : v ∈ CanonicalResidual.vars key) : v ∈ S := by
    rcases List.mem_append.mp ((Blocks.graph_labels pack.1 pack.2 v).mp seen) with inBody | inRows
    · obtain ⟨g,hg,inside⟩ := mem_support.mp inBody
      exact factorScope g hg v inside
    · obtain ⟨e,he,inside⟩ := XORSAT.mem_labels.mp inRows
      exact rowScope e he v inside
  have only (T : Finset Nat) (used : T ∈ Blocks.componentList pack.1 pack.2) : T = S := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ((Blocks.componentList_exact ..).mp used)
    exact CanonicalResidual.Components.component_eq hv seedLive (component_seed ..) (total v hv)
  have single : Blocks.componentList pack.1 pack.2 = [S] := by
    have nodup : (Blocks.componentList pack.1 pack.2).Nodup := List.nodup_dedup _
    cases shape : Blocks.componentList pack.1 pack.2 with
    | nil => simp [shape] at listed
    | cons T tail =>
      have head : T = S := only T (shape.symm ▸ List.mem_cons_self)
      subst T
      have notTail : S ∉ tail := (List.nodup_cons.mp (shape ▸ nodup)).1
      have empty : tail = [] := List.eq_nil_iff_forall_not_mem.mpr (fun q hq =>
        notTail ((only q (shape.symm ▸ List.mem_cons_of_mem _ hq)) ▸ hq))
      rw [empty]
  have factorFilter : Blocks.factorsAt pack.2 S = pack.2 := by
    apply List.filter_eq_self.mpr
    intro g hg
    obtain ⟨v,hv⟩ := each_factor_has_label f nonempty width hg
    exact (Blocks.meets_exact ..).mpr ⟨v,hv,factorScope g hg v hv⟩
  have rowWithLabel (e : Eqn) (he : e ∈ pack.1) : ∃ v, v ∈ e.vars := by
    obtain ⟨p,_,l,_,rfl⟩ := encoded_link f he
    exact ⟨master l.1,by simp [link]⟩
  have rowFilter : Blocks.rowsAt pack.1 S = pack.1 := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨v,hv⟩ := rowWithLabel e he
    exact (Blocks.meets_exact ..).mpr ⟨v,hv,rowScope e he v hv⟩
  have zeroFactors : Blocks.zeroFactors pack.2 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg empty
    obtain ⟨v,hv⟩ := each_factor_has_label f nonempty width hg
    rw [List.isEmpty_iff.mp empty] at hv
    exact List.not_mem_nil hv
  have zeroRows : Blocks.zeroRows pack.1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he empty
    obtain ⟨v,hv⟩ := rowWithLabel e he
    rw [List.isEmpty_iff.mp empty] at hv
    exact List.not_mem_nil hv
  change Blocks.solveWith check pack.1 pack.2 = check pack.1 pack.2
  simp [Blocks.solveWith,Blocks.makeZero,zeroFactors,zeroRows,alive,single,rowFilter,factorFilter]

private theorem constant_width (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    f.map List.length = List.replicate f.length 3 := by
  induction f with
  | nil => rfl
  | cons c tail ih =>
    simp only [List.map_cons,List.length_cons,List.replicate_succ,
      width c List.mem_cons_self,ih (fun q hq => width q (List.mem_cons_of_mem _ hq))]

theorem ternary_encode_counts (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    (encode f).1.length = 3*f.length ∧
      (encode f).2.map (fun g => g.2.length) = 1 :: List.replicate f.length 3 := by
  have zipLengths : f.zipIdx.map (fun p => p.1.length) = f.map List.length := by
    change f.zipIdx.map (List.length ∘ Prod.fst) = _
    rw [← List.map_map,List.zipIdx_map_fst]
  have uniform := constant_width f width
  constructor
  · simp [encode,List.length_flatMap,links,zipLengths,uniform,List.sum_replicate,Nat.mul_comm]
  · simp only [encode,List.map_cons,List.map_map]
    have mapped : f.zipIdx.map ((fun g : Factor => g.2.length) ∘ clauseFactor) =
        f.zipIdx.map (fun p => p.1.length) :=
      List.map_congr_left (fun p _ => by simp [clauseFactor])
    exact congrArg (List.cons 1) (mapped.trans (zipLengths.trans uniform))

private theorem option_growth (m : Nat) (many : 4 ≤ m) : 10*m+3 < 3^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases first : m = 3
    · subst m
      decide
    · have before := ih (by omega)
      rw [pow_succ]
      omega

theorem ternary_encode_symbolic_none (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3)
    (many : 4 ≤ f.length) :
    let p := settle (encode f)
    Symbolic.trySolve p.1 p.2 = none := by
  obtain ⟨rows,choices⟩ := ternary_encode_counts f width
  have factors : (encode f).2.length = f.length+1 := by simp [encode]
  apply settle_symbolic_none
  change 1 + 2*(encode f).1.length + (encode f).2.length +
    ((encode f).2.map (fun g => g.2.length)).sum < Symbolic.optionProduct (encode f).2
  unfold Symbolic.optionProduct
  rw [rows,factors,choices]
  have gap := option_growth f.length many
  simp [List.prod_replicate,List.sum_replicate]
  omega

theorem ternary_encode_target_route (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3)
    (many : 4 ≤ f.length) :
    let p := settle (encode f)
    acceptsComponentRows (encode f).1 (encode f).2 = checkWithTarget p.1 p.2 := by
  unfold acceptsComponentRows
  simp only [encode_prepare, encode_dispatch f (by omega) width]
  unfold checkBlock
  exact (congrArg (fun result => match result with
    | some b => b | none => checkWithTarget (settle (encode f)).1 (settle (encode f)).2)
    (ternary_encode_symbolic_none f width many))

theorem nae_target_route {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (expand : NAE.LargeUnions edges 4) (bad : ¬ ∃ a, NAE.Coloring edges a) :
    let f := NAE.encode edges
    let p := settle (encode f)
    decideThree f = checkWithTarget p.1 p.2 := by
  have enough : 4 < edges.card := by
    by_contra small
    obtain ⟨a,_,color⟩ := NAE.extend_coloring edges ∅ (fun _ => false) uniform
      (fun t inside live cap => expand t inside live (cap.trans (by omega)))
      (fun e he zero => False.elim (by
        have bound := Finset.card_le_card zero
        rw [uniform e he,Finset.card_empty] at bound
        omega)) (.inl (by simp))
    exact bad ⟨a,color⟩
  have count : (NAE.encode edges).length = 2*edges.card := by
    simp [NAE.encode,List.length_flatMap,List.sum_replicate,Nat.mul_comm]
  have each (c : Clause Nat) (hc : c ∈ NAE.encode edges) : c.length = 3 := by
    obtain ⟨e,he,b,rfl⟩ := NAE.mem_encode.mp hc
    simp [NAE.row,uniform e he]
  exact (nae_input_fallback uniform expand bad).2.trans (ternary_encode_target_route _ each (by omega))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.nae_target_route
