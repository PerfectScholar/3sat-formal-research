import ResidualNAEQuadraticSignedBalanceBoundaryAgreement
import ResidualNAEQuadraticSignedBalanceArticulationResources

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryDiscover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encVertices encBalances)
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem)
open ClosedComponentSqueeze (components components_closed components_poly components_count)
open PhaseJoin.Cofactor
open BoundaryAgreement (Valid support)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def strip (ports : Names) (r : Vertices) : Vertices := r.filter (fun l=> !ports.contains l.1)
def stripped (ports : Names) (rs : Balances) : Balances := rs.map (strip ports)
def interiors (ports : Names) (rs : Balances) : List Names := components (stripped ports rs)
def boundaryRows (ports : Names) (rs : Balances) : Balances := rs.filter (fun r=>(strip ports r).isEmpty)
def rawPieces (ports : Names) (rs : Balances) : List Balances :=
  boundaryRows ports rs::(interiors ports rs).map (localRows rs)
def split (ports : Names) (rs : Balances) : List Balances :=
  (rawPieces ports rs).filter (fun p=> !p.isEmpty)

theorem interior_off_port (ports : Names) (rs : Balances) {b : Names} (bm : b∈interiors ports rs)
    {v : Nat} (vm : v∈ports) : v∉b := by
  intro vb
  have scope := Blocks.block_scope (discover_mem.mp bm) vb
  have live := (Blocks.mem_active.mp scope).1
  obtain ⟨r,rm,bit,lm⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp rm
  have ne := (List.mem_filter.mp lm).2
  simp [vm] at ne

theorem row_closes (ports : Names) (rs : Balances) {b : Names} (bm : b∈interiors ports rs)
    {r : Vertices} (rm : r∈localRows rs b) {l : Vertex} (lm : l∈r) :
    l.1∈ports∨l.1∈b := by
  by_cases same : l.1∈ports
  · exact Or.inl same
  · obtain ⟨orig,q,qm,qb⟩ := mem_local.mp rm
    have off : q.1∉ports := fun eq=>(interior_off_port ports rs bm eq) qb
    have rstrip : strip ports r∈localRows (stripped ports rs) b :=
      mem_local.mpr ⟨List.mem_map_of_mem orig,q,List.mem_filter.mpr ⟨qm,by simp [off]⟩,qb⟩
    exact Or.inr (components_closed bm rstrip (List.mem_filter.mpr ⟨lm,by simp [same]⟩))

theorem component_for_literal (ports : Names) (rs : Balances) {r : Vertices} (rm : r∈rs)
    {l : Vertex} (lm : l∈r) (off : l.1∉ports) :
    ∃ b∈interiors ports rs,r∈localRows rs b := by
  have use : l.1∈CNF.distinctVars (stripped ports rs) :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨strip ports r,List.mem_map_of_mem rm,l.2,List.mem_filter.mpr ⟨lm,by simp [off]⟩⟩)
  obtain ⟨b,bm,lb⟩ := Components.component_covers (stripped ports rs) l.1 use
  exact ⟨b,bm,mem_local.mpr ⟨rm,l,lm,lb⟩⟩

theorem boundary_only (ports : Names) (rs : Balances) {r : Vertices} (rm : r∈boundaryRows ports rs)
    {l : Vertex} (lm : l∈r) : l.1∈ports := by
  by_contra off
  have hit : l∈strip ports r := List.mem_filter.mpr ⟨lm,by simp [off]⟩
  have empty := List.isEmpty_iff.mp (List.mem_filter.mp rm).2
  rw [empty] at hit
  contradiction

theorem piece_kind (ports : Names) (rs : Balances) {p : Balances} (pm : p∈split ports rs) :
    p=boundaryRows ports rs∨∃ b∈interiors ports rs,p=localRows rs b := by
  rcases List.mem_cons.mp (List.mem_filter.mp pm).1 with boundary|inner
  · exact Or.inl boundary
  · obtain ⟨b,bm,eq⟩ := List.mem_map.mp inner
    exact Or.inr ⟨b,bm,eq.symm⟩

theorem piece_sublist (ports : Names) (rs : Balances) {p : Balances} (pm : p∈split ports rs) : p.Sublist rs := by
  rcases piece_kind ports rs pm with rfl|⟨b,_,rfl⟩ <;> exact List.filter_sublist

theorem covers (ports : Names) (rs : Balances) (r : Vertices) :
    r∈rs↔∃ p∈split ports rs,r∈p := by
  constructor
  · intro rm
    by_cases boundary : r∈boundaryRows ports rs
    · refine ⟨boundaryRows ports rs,List.mem_filter.mpr ⟨List.mem_cons_self,?_⟩,boundary⟩
      have ne : boundaryRows ports rs≠[] := fun h=>List.not_mem_nil (h ▸ boundary)
      simpa [List.isEmpty_iff] using ne
    · have nonempty : (strip ports r).isEmpty=false := by
        cases h : (strip ports r).isEmpty with
        | false => rfl
        | true => exact (boundary (List.mem_filter.mpr ⟨rm,h⟩)).elim
      have ne : strip ports r≠[] := fun eq=>by simp [eq] at nonempty
      obtain ⟨q,qs⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨qm,off⟩ := List.mem_filter.mp qs
      obtain ⟨b,bm,rb⟩ := component_for_literal ports rs rm qm (by simpa using off)
      refine ⟨localRows rs b,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem bm),?_⟩,rb⟩
      have ne : localRows rs b≠[] := fun h=>List.not_mem_nil (h ▸ rb)
      simpa [List.isEmpty_iff] using ne
  · rintro ⟨p,pm,rp⟩
    exact (piece_sublist ports rs pm).subset rp

theorem piece_for_interior (ports : Names) (rs : Balances) {p : Balances} (pm : p∈split ports rs)
    {v : Nat} (vp : v∈support p) (off : v∉ports) :
    ∃ b∈interiors ports rs,v∈b ∧ p=localRows rs b := by
  obtain ⟨r,rm,vr⟩ := List.mem_flatMap.mp vp
  obtain ⟨l,lm,eq⟩ := List.mem_map.mp vr
  rcases piece_kind ports rs pm with boundary|⟨b,bm,inner⟩
  · exact (off (eq ▸ boundary_only ports rs (boundary ▸ rm) lm)).elim
  · have close := row_closes ports rs bm (inner ▸ rm) lm
    exact ⟨b,bm,eq ▸ (close.resolve_left (fun h=>off (eq ▸ h))),inner⟩

theorem valid (ports : Names) (rs : Balances) : Valid rs (split ports rs) ports := by
  refine ⟨covers ports rs,?_⟩
  intro p pm q qm x xp xq off
  obtain ⟨b,bm,xb,ep⟩ := piece_for_interior ports rs pm xp off
  obtain ⟨c,cm,xc,eq⟩ := piece_for_interior ports rs qm xq off
  have h := Components.component_overlap (stripped ports rs) bm cm xb xc
  rw [ep,eq,h]

def selectors (ports : Names) (rs : Balances) : List (Option Names) :=
  none::(interiors ports rs).map some

def select (ports : Names) (b : Option Names) (r : Vertices) : Bool :=
  match b with
  | none => (strip ports r).isEmpty
  | some b => TwoTerminal.touches b r

theorem selector_unique (ports : Names) (rs : Balances) (r : Vertices) (rm : r∈rs)
    {b c : Option Names} (bm : b∈selectors ports rs) (cm : c∈selectors ports rs)
    (bh : select ports b r=true) (ch : select ports c r=true) : b=c := by
  cases b with
  | none =>
    cases c with
    | none => rfl
    | some c =>
      have cint : c∈interiors ports rs := by simpa [selectors] using cm
      have first : r∈boundaryRows ports rs := List.mem_filter.mpr ⟨rm,bh⟩
      have second : r∈localRows rs c := List.mem_filter.mpr ⟨rm,ch⟩
      obtain ⟨_,l,lm,lc⟩ := mem_local.mp second
      exact ((interior_off_port ports rs cint (boundary_only ports rs first lm)) lc).elim
  | some b =>
    have bint : b∈interiors ports rs := by simpa [selectors] using bm
    have first : r∈localRows rs b := List.mem_filter.mpr ⟨rm,bh⟩
    cases c with
    | none =>
      have second : r∈boundaryRows ports rs := List.mem_filter.mpr ⟨rm,ch⟩
      obtain ⟨_,l,lm,lb⟩ := mem_local.mp first
      exact ((interior_off_port ports rs bint (boundary_only ports rs second lm)) lb).elim
    | some c =>
      have cint : c∈interiors ports rs := by simpa [selectors] using cm
      have second : r∈localRows rs c := List.mem_filter.mpr ⟨rm,ch⟩
      obtain ⟨_,l,lm,lc⟩ := mem_local.mp second
      rcases row_closes ports rs bint first lm with port|lb
      · exact ((interior_off_port ports rs cint port) lc).elim
      · exact congrArg some (Components.component_overlap (stripped ports rs) bint cint lb lc)

theorem selector_count (ports : Names) (rs : Balances) (r : Vertices) (rm : r∈rs) :
    ((selectors ports rs).filter (fun b=>select ports b r)).length≤1 := by
  let bs := (selectors ports rs).filter (fun b=>select ports b r)
  have nd : (selectors ports rs).Nodup := by
    unfold selectors
    refine List.nodup_cons.mpr ⟨by simp,?_⟩
    exact (components_count (stripped ports rs)).1.map (fun _ _ h=>Option.some.inj h)
  have unique : bs.Nodup := nd.filter _
  change bs.length≤1
  by_cases h : bs=[]
  · simp [h]
  · obtain ⟨b,bm⟩ := List.exists_mem_of_ne_nil _ h
    have sub : bs⊆[b] := by
      intro c cm
      obtain ⟨b0,b1⟩ := List.mem_filter.mp bm
      obtain ⟨c0,c1⟩ := List.mem_filter.mp cm
      exact List.mem_singleton.mpr (selector_unique ports rs r rm c0 b0 c1 b1)
    exact unique.length_le_of_subset sub

theorem raw_pieces_filter (ports : Names) (rs : Balances) :
    rawPieces ports rs=(selectors ports rs).map (fun b=>rs.filter (select ports b)) := by
  unfold rawPieces selectors
  rw [List.map_cons,List.map_map]
  rfl

theorem split_mass (ports : Names) (rs : Balances) : Articulation.mass (split ports rs)≤rs.length := by
  have raw : Articulation.mass (rawPieces ports rs)≤rs.length := by
    rw [Articulation.mass,raw_pieces_filter,List.map_map]
    exact Articulation.filter_mass_le rs (selectors ports rs) (select ports) (selector_count ports rs)
  have sub : (split ports rs).Sublist (rawPieces ports rs) := List.filter_sublist
  exact ((sub.map List.length).sum_le_sum (fun n _=>Nat.zero_le n)).trans raw

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev P := encList RS
private abbrev Ns := encList N
private abbrev Z := encList Ns
private abbrev J := encPair Ns RS

theorem strip_poly : ComputableInPolyTime (fun p : Names×Vertices=>strip p.1 p.2) (encPair Ns R) R := by
  let K := encPair Ns R
  exact filterWithInput (test:=fun (p : Names×Vertices) l=> !p.1.contains l.1) (snd Ns R)
    (bool_not.comp (contains (fst K L).fst' (snd K L).fst'))

theorem stripped_poly : ComputableInPolyTime (fun p : Names×Balances=>stripped p.1 p.2) J RS :=
  mapWithInput (f:=fun (p : Names×Balances) r=>strip p.1 r) (snd Ns RS)
    (strip_poly.comp ((fst J R).fst'.prod (snd J R)))

theorem interiors_poly : ComputableInPolyTime (fun p : Names×Balances=>interiors p.1 p.2) J Z :=
  components_poly.comp stripped_poly

theorem boundary_rows_poly : ComputableInPolyTime (fun p : Names×Balances=>boundaryRows p.1 p.2) J RS :=
  filterWithInput (test:=fun (p : Names×Balances) r=>(strip p.1 r).isEmpty) (snd Ns RS)
    ((listIsEmpty' L).comp (strip_poly.comp ((fst J R).fst'.prod (snd J R))))

theorem raw_pieces_poly : ComputableInPolyTime (fun p : Names×Balances=>rawPieces p.1 p.2) J P := by
  let loc := mapWithInput (f:=fun (p : Names×Balances) b=>localRows p.2 b)
    interiors_poly (TwoTerminal.localRows_poly.comp ((fst J Ns).snd'.prod (snd J Ns)))
  exact cons' boundary_rows_poly loc

theorem split_poly : ComputableInPolyTime (fun p : Names×Balances=>split p.1 p.2) J P :=
  (filter (bool_not.comp (listIsEmpty' R))).comp raw_pieces_poly

#print axioms valid
#print axioms piece_sublist
#print axioms split_mass
#print axioms split_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryDiscover
