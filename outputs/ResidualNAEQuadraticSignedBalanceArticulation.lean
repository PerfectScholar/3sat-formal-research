import ResidualNAEQuadraticSignedBalanceComponents

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encVertices encBalances)
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem)
open ClosedComponentSqueeze (components components_closed components_poly)
open PhaseJoin.Cofactor
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def strip (v : Nat) (r : Vertices) : Vertices := r.filter (fun l=>l.1 != v)
def stripped (v : Nat) (rs : Balances) : Balances := rs.map (strip v)
def interiors (v : Nat) (rs : Balances) : List Names := components (stripped v rs)

def boundaryRows (v : Nat) (rs : Balances) : Balances := rs.filter (fun r=>(strip v r).isEmpty)

def rawPieces (v : Nat) (rs : Balances) : List Balances :=
  boundaryRows v rs::(interiors v rs).map (localRows rs)

def splitAt (v : Nat) (rs : Balances) : List Balances :=
  (rawPieces v rs).filter (fun p=> !p.isEmpty)

theorem interior_no_pivot (v : Nat) (rs : Balances) {b : Names} (bm : b∈interiors v rs) : v∉b := by
  intro vb
  have scope := Blocks.block_scope (discover_mem.mp bm) vb
  have live := (Blocks.mem_active.mp scope).1
  obtain ⟨r,rm,bit,lm⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp rm
  have ne := (List.mem_filter.mp lm).2
  simp at ne

theorem row_closes (v : Nat) (rs : Balances) {b : Names} (bm : b∈interiors v rs)
    {r : Vertices} (rm : r∈localRows rs b) {l : Vertex} (lm : l∈r) :
    l.1=v∨l.1∈b := by
  by_cases same : l.1=v
  · exact Or.inl same
  · obtain ⟨orig,q,qm,qb⟩ := mem_local.mp rm
    have off : q.1≠v := fun eq=>(interior_no_pivot v rs bm) (eq ▸ qb)
    have rstrip : strip v r∈localRows (stripped v rs) b :=
      mem_local.mpr ⟨List.mem_map_of_mem orig,q,List.mem_filter.mpr ⟨qm,by simp [off]⟩,qb⟩
    exact Or.inr (components_closed bm rstrip (List.mem_filter.mpr ⟨lm,by simp [same]⟩))

theorem component_for_literal (v : Nat) (rs : Balances) {r : Vertices} (rm : r∈rs)
    {l : Vertex} (lm : l∈r) (off : l.1≠v) :
    ∃ b∈interiors v rs,r∈localRows rs b := by
  have use : l.1∈CNF.distinctVars (stripped v rs) :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨strip v r,List.mem_map_of_mem rm,l.2,List.mem_filter.mpr ⟨lm,by simp [off]⟩⟩)
  obtain ⟨b,bm,lb⟩ := Components.component_covers (stripped v rs) l.1 use
  exact ⟨b,bm,mem_local.mpr ⟨rm,l,lm,lb⟩⟩

theorem boundary_only (v : Nat) (rs : Balances) {r : Vertices} (rm : r∈boundaryRows v rs)
    {l : Vertex} (lm : l∈r) : l.1=v := by
  by_contra off
  have hit : l∈strip v r := List.mem_filter.mpr ⟨lm,by simp [off]⟩
  have empty := List.isEmpty_iff.mp (List.mem_filter.mp rm).2
  rw [empty] at hit
  contradiction

theorem raw_piece_subset (v : Nat) (rs : Balances) {p : Balances} (pm : p∈rawPieces v rs) : p⊆rs := by
  rcases List.mem_cons.mp pm with boundary|inner
  · subst p
    exact fun r rm=>(List.mem_filter.mp rm).1
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp inner
    exact fun r rm=>(mem_local.mp rm).1

theorem split_piece_subset (v : Nat) (rs : Balances) {p : Balances} (pm : p∈splitAt v rs) : p⊆rs :=
  raw_piece_subset v rs (List.mem_filter.mp pm).1

theorem flip_assignment_tally (a : Nat→Bool) (r : Vertices) : tally (fun x=> !a x) r= -tally a r := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    rw [tally_cons,tally_cons,ih]
    have h : sign (fun x=> !a x) l= -sign a l := by
      rcases l with ⟨x,b⟩
      cases b <;> cases hx : a x <;> simp [sign,Literal.eval,hx]
    rw [h]
    ring

def normalize (v : Nat) (a : Nat→Bool) (x : Nat) : Bool := a x ^^ a v

theorem normalize_at (v : Nat) (a : Nat→Bool) : normalize v a v=false := by
  cases h : a v <;> simp [normalize,h]

theorem normalize_fit (v : Nat) (a : Nat→Bool) (rs : Balances) (fit : HoldsBalances a rs) :
    HoldsBalances (normalize v a) rs := by
  intro r rm
  have h := fit r rm
  cases e : a v with
  | false =>
    have eq : normalize v a=a := by funext x; simp [normalize,e]
    rwa [eq]
  | true =>
    have eq : normalize v a=(fun x=> !a x) := by funext x; simp [normalize,e]
    simpa [eq,flip_assignment_tally,abs_neg] using h

theorem split_exact (v : Nat) (rs : Balances) :
    (∃ a : Nat→Bool,HoldsBalances a rs)↔
      ∀ p∈splitAt v rs,∃ a : Nat→Bool,HoldsBalances a p := by
  constructor
  · rintro ⟨a,fit⟩ p pm
    exact ⟨a,fun r rm=>fit r (split_piece_subset v rs pm rm)⟩
  · intro localModels
    classical
    have allRaw (p : Balances) (pm : p∈rawPieces v rs) : ∃ a : Nat→Bool,HoldsBalances a p := by
      by_cases empty : p=[]
      · simp [empty,HoldsBalances]
      · exact localModels p (List.mem_filter.mpr ⟨pm,by simpa [List.isEmpty_iff] using empty⟩)
    let model (b : Names) : Nat→Bool :=
      normalize v (if hb : b∈interiors v rs then Classical.choose
        (allRaw (localRows rs b) (List.mem_cons_of_mem _ (List.mem_map_of_mem hb))) else fun _=>false)
    have model_fit (b : Names) (bm : b∈interiors v rs) : HoldsBalances (model b) (localRows rs b) := by
      apply normalize_fit
      simpa [model,bm] using Classical.choose_spec
        (allRaw (localRows rs b) (List.mem_cons_of_mem _ (List.mem_map_of_mem bm)))
    have model_at (b : Names) : model b v=false := normalize_at v _
    let edgeModel := normalize v (Classical.choose (allRaw (boundaryRows v rs) List.mem_cons_self))
    have edgeFit : HoldsBalances edgeModel (boundaryRows v rs) :=
      normalize_fit v _ _ (Classical.choose_spec (allRaw _ List.mem_cons_self))
    let owner (x : Nat) := (interiors v rs).find? (fun b=>b.contains x)
    let out (x : Nat) := if x=v then false else (owner x).elim false (fun b=>model b x)
    have owner_eq (x : Nat) (b : Names) (bm : b∈interiors v rs) (xb : x∈b) : owner x=some b := by
      cases h : owner x with
      | none =>
        have no := List.find?_eq_none.mp h b bm
        rw [List.contains_iff_mem.mpr xb] at no
        contradiction
      | some c =>
        have cm : c∈interiors v rs := List.mem_of_find?_eq_some h
        have xc : x∈c := List.contains_iff_mem.mp (List.find?_some (p:=fun (b : Names)=>b.contains x) h)
        rw [Components.component_overlap (stripped v rs) cm bm xc xb]
    refine ⟨out,?_⟩
    intro r rm
    by_cases boundary : r∈boundaryRows v rs
    · have agree (l : Vertex) (lm : l∈r) : out l.1=edgeModel l.1 := by
        have same := boundary_only v rs boundary lm
        rw [same]
        simp [out,edgeModel,normalize_at]
      rw [Components.tally_agree out edgeModel r agree]
      exact edgeFit r boundary
    · have nonempty : (strip v r).isEmpty=false := by
        cases h : (strip v r).isEmpty with
        | false => rfl
        | true => exact (boundary (List.mem_filter.mpr ⟨rm,h⟩)).elim
      have ne : strip v r≠[] := fun eq=>by simp [eq] at nonempty
      obtain ⟨q,qs⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨qm,off⟩ := List.mem_filter.mp qs
      obtain ⟨b,bm,rb⟩ := component_for_literal v rs rm qm (by simpa using off)
      have agree (l : Vertex) (lm : l∈r) : out l.1=model b l.1 := by
        rcases row_closes v rs bm rb lm with same|lb
        · rw [same,model_at]
          simp [out]
        · have different : l.1≠v := fun eq=>(interior_no_pivot v rs bm) (eq ▸ lb)
          simp [out,different,owner_eq l.1 b bm lb]
      rw [Components.tally_agree out (model b) r agree]
      exact model_fit b bm r rb

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev P := encList RS
private abbrev Ns := encList N
private abbrev Z := encList Ns
private abbrev J := encPair N RS

theorem strip_poly : ComputableInPolyTime (fun p : Nat×Vertices=>strip p.1 p.2) (encPair N R) R := by
  let K := encPair N R
  exact filterWithInput (test:=fun (p : Nat×Vertices) l=>l.1 != p.1) (snd N R)
    (bool_not.comp (beq (snd K L).fst' (fst K L).fst'))

theorem stripped_poly : ComputableInPolyTime (fun p : Nat×Balances=>stripped p.1 p.2) J RS :=
  mapWithInput (f:=fun (p : Nat×Balances) r=>strip p.1 r) (snd N RS)
    (strip_poly.comp ((fst J R).fst'.prod (snd J R)))

theorem interiors_poly : ComputableInPolyTime (fun p : Nat×Balances=>interiors p.1 p.2) J Z :=
  components_poly.comp stripped_poly

theorem boundary_rows_poly : ComputableInPolyTime (fun p : Nat×Balances=>boundaryRows p.1 p.2) J RS :=
  filterWithInput (test:=fun (p : Nat×Balances) r=>(strip p.1 r).isEmpty) (snd N RS)
    ((listIsEmpty' L).comp (strip_poly.comp ((fst J R).fst'.prod (snd J R))))

theorem raw_pieces_poly : ComputableInPolyTime (fun p : Nat×Balances=>rawPieces p.1 p.2) J P := by
  let loc := mapWithInput (f:=fun (p : Nat×Balances) b=>localRows p.2 b)
    interiors_poly (TwoTerminal.localRows_poly.comp ((fst J Ns).snd'.prod (snd J Ns)))
  exact cons' boundary_rows_poly loc

theorem split_poly : ComputableInPolyTime (fun p : Nat×Balances=>splitAt p.1 p.2) J P :=
  (filter (bool_not.comp (listIsEmpty' R))).comp raw_pieces_poly

#print axioms row_closes
#print axioms normalize_fit
#print axioms split_exact
#print axioms split_piece_subset
#print axioms split_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation
