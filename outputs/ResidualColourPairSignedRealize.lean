import ResidualColourPairFeedbackPairsNative
import Mathlib.Data.Nat.Pairing

/-! Realize a scoped graph and an equality support graph by width-two connectors. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Realize

open Erase (Pattern inspect kept erase outsideNeighbours)
open ColourDomain.HallPeel (mem_neighbourhood)

def node (i : Nat) : Nat := 2*i + 2

def wire (e : Edge) : Edge := (node e.1,node e.2)

def connector (e : Edge) : Nat := 2*Nat.pair e.1 e.2 + 3

def links (e : Edge) : List Edge :=
  [(connector e,0),(connector e,node e.1),(connector e,node e.2)]

def bank (support : List Edge) : List Nat := 1 :: support.map connector

def make (g : Graph) (support : List Edge) : Graph :=
  (0 :: (bank support ++ g.1.map node), (1,0) :: (g.2.map wire ++ support.flatMap links))

def view (g : Graph) (support : List Edge) : Pattern := inspect (make g support,0)

def OrderedSupport (g : Graph) (support : List Edge) : Prop :=
  ∀ e ∈ support, e.1 ∈ g.1 ∧ e.2 ∈ g.1 ∧ e.1 < e.2

theorem node_injective : Function.Injective node := by
  intro a b eq
  unfold node at eq
  omega

theorem connector_injective : Function.Injective connector := by
  intro a b eq
  unfold connector at eq
  obtain ⟨left,right⟩ := Nat.pair_eq_pair.mp (show Nat.pair a.1 a.2 = Nat.pair b.1 b.2 by omega)
  exact Prod.ext left right

theorem node_positive (x : Nat) : 1 < node x := by unfold node; omega

theorem connector_above (e : Edge) : 1 < connector e := by unfold connector; omega

theorem node_ne_connector (x : Nat) (e : Edge) : node x ≠ connector e := by
  unfold node connector
  omega

theorem node_not_bank (support : List Edge) (x : Nat) : node x ∉ bank support := by
  intro h
  rcases List.mem_cons.mp h with eq | within
  · exact (Nat.ne_of_gt (node_positive x)) eq
  · obtain ⟨e,_,eq⟩ := List.mem_map.mp within
    exact node_ne_connector x e eq.symm

theorem bank_nonzero {support : List Edge} {x : Nat} (h : x ∈ bank support) : x ≠ 0 := by
  rcases List.mem_cons.mp h with eq | within
  · omega
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp within
    have := connector_above e
    omega

theorem make_edges (g : Graph) (support : List Edge) (u v : Nat) :
    (u,v) ∈ (make g support).2 ↔
      (u = 1 ∧ v = 0) ∨ (∃ e ∈ g.2, u = node e.1 ∧ v = node e.2) ∨
        ∃ q ∈ support,u = connector q ∧ (v = 0 ∨ v = node q.1 ∨ v = node q.2) := by
  simp only [make,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap,links,wire,Prod.mk.injEq,
    List.not_mem_nil,or_false]
  constructor
  · rintro (dummy | core | ⟨q,active,group⟩)
    · exact .inl dummy
    · obtain ⟨e,he,eq⟩ := core
      exact .inr (.inl ⟨e,he,eq.1.symm,eq.2.symm⟩)
    · rcases group with a | b | c
      · exact .inr (.inr ⟨q,active,a.1,.inl a.2⟩)
      · exact .inr (.inr ⟨q,active,b.1,.inr (.inl b.2)⟩)
      · exact .inr (.inr ⟨q,active,c.1,.inr (.inr c.2)⟩)
  · rintro (dummy | ⟨e,he,e₁,e₂⟩ | ⟨q,hq,eq,ends⟩)
    · exact .inl dummy
    · exact .inr (.inl ⟨e,he,e₁.symm,e₂.symm⟩)
    · refine .inr (.inr ⟨q,hq,?_⟩)
      rcases ends with h | h | h
      · exact .inl ⟨eq,h⟩
      · exact .inr (.inl ⟨eq,h⟩)
      · exact .inr (.inr ⟨eq,h⟩)

private theorem edges_first_pos {g : Graph} {support : List Edge} {u v : Nat}
    (link : (u,v) ∈ (make g support).2) : u ≠ 0 := by
  rcases (make_edges ..).mp link with ⟨eq,_⟩ | ⟨e,_,eq,_⟩ | ⟨q,_,eq,_⟩
  · omega
  · have := node_positive e.1
    omega
  · have := connector_above q
    omega

theorem hub_adjacent (g : Graph) (support : List Edge) (v : Nat) :
    adjacent (make g support) 0 v = true ↔ v ∈ bank support := by
  rw [adjacent_iff]
  constructor
  · rintro (impossible | good)
    · exact ((edges_first_pos impossible) rfl).elim
    · rcases (make_edges ..).mp good with ⟨eq,_⟩ | ⟨e,_,_,endEq⟩ | ⟨q,hq,eq,_⟩
      · exact List.mem_cons.mpr (.inl eq)
      · exact (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one (node_positive e.2)) endEq.symm).elim
      · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨q,hq,eq.symm⟩))
  · intro active
    apply Or.inr
    apply (make_edges ..).mpr
    rcases List.mem_cons.mp active with eq | found
    · exact .inl ⟨eq,rfl⟩
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp found
      exact .inr (.inr ⟨q,hq,eq.symm,.inl rfl⟩)

theorem spare_adjacent (g : Graph) (support : List Edge) (v : Nat) :
    adjacent (make g support) v 1 = true ↔ v = 0 := by
  rw [adjacent_iff]
  constructor
  · rintro (once | twice)
    · rcases (make_edges ..).mp once with ⟨_,impossible⟩ | ⟨e,_,_,impossible⟩ | ⟨q,_,_,endEq⟩
      · omega
      · have := node_positive e.2
        omega
      · rcases endEq with z | x | y
        · omega
        · have := node_positive q.1
          omega
        · have := node_positive q.2
          omega
    · rcases (make_edges ..).mp twice with ⟨_,eq⟩ | ⟨e,_,impossible,_⟩ | ⟨q,_,impossible,_⟩
      · exact eq
      · have := node_positive e.1
        omega
      · have := connector_above q
        omega
  · rintro rfl
    exact .inr ((make_edges ..).mpr (.inl ⟨rfl,rfl⟩))

theorem view_bank {g : Graph} {support : List Edge} {v : Nat} :
    v ∈ (view g support).2.2 ↔ v ∈ bank support := by
  rw [show (view g support).2.2 = ColourDomain.HallPeel.neighbourhood (make g support) 0 from rfl,
    mem_neighbourhood,hub_adjacent]
  exact ⟨And.right,fun h => ⟨by simp [make,h],h⟩⟩

theorem view_hub {g : Graph} {support : List Edge} {v : Nat} :
    v ∈ (view g support).2.1 ↔ v = 0 := by
  change v ∈ Erase.twinClass (make g support) 0 ↔ _
  rw [Erase.twin_mem]
  constructor
  · intro hv
    have adjacentSpare := (spare_adjacent g support 0).mpr rfl
    have live : 1 ∈ (make g support).1 := by simp [make,bank]
    exact (spare_adjacent g support v).mp ((hv.2 1 live).trans adjacentSpare)
  · rintro rfl
    exact ⟨List.mem_cons_self,fun _ _ => rfl⟩

theorem view_exterior {g : Graph} {support : List Edge} {v : Nat} :
    v ∈ (erase (view g support)).1 ↔ v ∈ g.1.map node := by
  rw [Erase.erase_mem,Erase.kept_iff,view_bank,view_hub]
  constructor
  · rintro ⟨live,noHub,noBank⟩
    change v ∈ (make g support).1 at live
    have h : v = 0 ∨ v ∈ bank support ∨ v ∈ g.1.map node := by simpa only [make,List.mem_cons,List.mem_append] using live
    exact (h.resolve_left noHub).resolve_left noBank
  · intro vUsed
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp vUsed
    have pos := node_positive x
    exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hx)),
      by omega,node_not_bank support x⟩

theorem view_edges {g : Graph} {support : List Edge} {w : Edge}
    (scopeOk : PairQuotient.ScopedEdges g) :
    w ∈ (erase (view g support)).2 ↔ w ∈ g.2.map wire := by
  constructor
  · intro used
    obtain ⟨edge,live⟩ := List.mem_filter.mp used
    have ⟨a,_⟩ := (Bool.and_eq_true_iff.mp live).imp List.contains_iff_mem.mp List.contains_iff_mem.mp
    obtain ⟨u,_,same⟩ := List.mem_map.mp (view_exterior.mp a)
    rcases (make_edges g support w.1 w.2).mp edge with ⟨first,_⟩ | ⟨e,he,h1,h2⟩ | ⟨q,_,first,_⟩
    · have := node_positive u
      omega
    · exact List.mem_map.mpr ⟨e,he,Prod.ext h1.symm h2.symm⟩
    · exact (node_ne_connector u q (same.trans first)).elim
  · intro used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨a,b⟩ := scopeOk e he
    exact List.mem_filter.mpr ⟨(make_edges ..).mpr (.inr (.inl ⟨e,he,rfl,rfl⟩)),
      Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (view_exterior.mpr (List.mem_map_of_mem a)),
        List.contains_iff_mem.mpr (view_exterior.mpr (List.mem_map_of_mem b))⟩⟩

private theorem view_outside {g : Graph} {support : List Edge} {c v : Nat} :
    v ∈ outsideNeighbours (view g support) c ↔
      v ∈ g.1.map node ∧ adjacent (make g support) c v = true := by
  rw [outsideNeighbours,List.mem_filter,mem_neighbourhood,← view_exterior (g := g) (support := support),
    Erase.erase_mem]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem spare_outside (g : Graph) (support : List Edge) : outsideNeighbours (view g support) 1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v live
  obtain ⟨out,edge⟩ := view_outside.mp live
  have zero := (spare_adjacent g support v).mp ((adjacent_symm _ _ _).trans edge)
  obtain ⟨x,_,eq⟩ := List.mem_map.mp out
  have := node_positive x
  omega

private theorem connector_link {g : Graph} {support : List Edge} {q : Edge} (hq : q ∈ support) (x : Nat) :
    adjacent (make g support) (connector q) (node x) = true ↔ x = q.1 ∨ x = q.2 := by
  rw [adjacent_iff]
  constructor
  · rintro (forward | backward)
    · rcases (make_edges ..).mp forward with ⟨eq,_⟩ | ⟨e,_,eq,_⟩ | ⟨q',_,eq,y⟩
      · have := connector_above q
        omega
      · exact (node_ne_connector e.1 q eq.symm).elim
      · obtain rfl := connector_injective eq
        rcases y with impossible | fst | snd
        · have := node_positive x
          omega
        · exact .inl (node_injective fst)
        · exact .inr (node_injective snd)
    · rcases (make_edges ..).mp backward with ⟨eq,_⟩ | ⟨e,_,_,eq⟩ | ⟨e,_,eq,_⟩
      · have := node_positive x
        omega
      · exact (node_ne_connector e.2 q eq.symm).elim
      · exact (node_ne_connector x e eq).elim
  · intro h
    apply Or.inl
    apply (make_edges ..).mpr
    exact .inr (.inr ⟨q,hq,rfl,.inr (h.imp (congrArg node) (congrArg node))⟩)

theorem connector_outside {g : Graph} {support : List Edge} (valid : OrderedSupport g support)
    {q : Edge} (used : q ∈ support) :
    (outsideNeighbours (view g support) (connector q)).Perm [node q.1,node q.2] := by
  obtain ⟨a,b,lt⟩ := valid q used
  have distinct : node q.1 ≠ node q.2 := fun h => (Nat.ne_of_lt lt) (node_injective h)
  have finite : [node q.1,node q.2].Nodup := by simp [distinct]
  apply (List.perm_ext_iff_of_nodup (outside_nodup ..) finite).mpr
  intro v
  rw [view_outside,List.mem_pair]
  constructor
  · rintro ⟨outside,edge⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp outside
    exact ((connector_link used x).mp edge).imp (congrArg node) (congrArg node)
  · rintro (rfl | rfl)
    · exact ⟨List.mem_map_of_mem a,(connector_link used _).mpr (.inl rfl)⟩
    · exact ⟨List.mem_map_of_mem b,(connector_link used _).mpr (.inr rfl)⟩

private theorem independent_bank {g : Graph} {support : List Edge} {u v : Nat}
    (left : u ∈ bank support) (right : v ∈ bank support) : adjacent (make g support) u v = false := by
  have no {a b : Nat} (ha : a ∈ bank support) (hb : b ∈ bank support) : (a,b) ∉ (make g support).2 := by
    intro edge
    rcases (make_edges ..).mp edge with ⟨_,eq⟩ | ⟨e,_,eq,_⟩ | ⟨e,_,_,h⟩
    · exact bank_nonzero hb eq
    · exact node_not_bank support e.1 (eq ▸ ha)
    · rcases h with z | x | y
      · exact bank_nonzero hb z
      · exact node_not_bank support e.1 (x ▸ hb)
      · exact node_not_bank support e.2 (y ▸ hb)
  exact Bool.eq_false_iff.mpr (fun h => (adjacent_iff.mp h).elim (no left right) (no right left))

theorem view_shape {g : Graph} {support : List Edge} (valid : OrderedSupport g support) :
    shape (view g support) = true := by
  apply List.all_eq_true.mpr
  intro c chosen
  have inBank := view_bank.mp chosen
  have notHub : c ∉ (view g support).2.1 := fun h => bank_nonzero inBank (view_hub.mp h)
  have independent : (view g support).2.2.all (fun d => !adjacent (make g support) c d) = true := by
    exact List.all_eq_true.mpr fun d hd => by simp [independent_bank inBank (view_bank.mp hd)]
  have width : (outsideNeighbours (view g support) c).length ≤ 2 := by
    rcases List.mem_cons.mp inBank with rfl | rest
    · simp [spare_outside]
    · obtain ⟨q,used,rfl⟩ := List.mem_map.mp rest
      exact (connector_outside valid used).length_eq.le
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simpa using notHub,independent⟩,decide_eq_true width⟩

private theorem sorted_wire {q : Edge} (lt : q.1 < q.2) : node q.1 < node q.2 := by unfold node; omega

private theorem canon_wire {q : Edge} (lt : q.1 < q.2) {a b : Nat}
    (permuted : [a,b].Perm [node q.1,node q.2]) : canon (a,b) = wire q := by
  have pos := sorted_wire lt
  have ha := List.mem_pair.mp (permuted.mem_iff.mp (List.mem_cons_self : a ∈ [a,b]))
  have hb := List.mem_pair.mp (permuted.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self : b ∈ [a,b]))
  have both : a ≠ b := by
    have nodup : [a,b].Nodup := permuted.nodup_iff.mpr (by simp [Nat.ne_of_lt pos])
    simpa using nodup
  rcases ha with one | one <;> rcases hb with two | two
  · exact (both (one.trans two.symm)).elim
  · simp [canon,wire,one,two,pos.le]
  · simp [canon,wire,one,two,not_le_of_gt pos]
  · exact (both (one.trans two.symm)).elim

theorem view_table {g : Graph} {support : List Edge} (valid : OrderedSupport g support) {w : Edge} :
    w ∈ table (view g support) ↔ w ∈ support.map wire := by
  constructor
  · intro h
    obtain ⟨c,hc,a,b,outs,rfl⟩ := table_mem.mp h
    rcases List.mem_cons.mp (view_bank.mp hc) with rfl | other
    · rw [spare_outside] at outs
      contradiction
    · obtain ⟨q,used,rfl⟩ := List.mem_map.mp other
      have h := connector_outside valid used
      rw [outs] at h
      rw [canon_wire (valid q used).2.2 h]
      exact List.mem_map_of_mem used
  · rintro used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
    have perm := connector_outside valid hq
    have len : (outsideNeighbours (view g support) (connector q)).length = 2 := perm.length_eq
    obtain ⟨a,b,eq⟩ := List.length_eq_two.mp len
    have seen : connector q ∈ (view g support).2.2 :=
      view_bank.mpr (List.mem_cons.mpr (.inr (List.mem_map_of_mem hq)))
    rw [eq] at perm
    exact table_mem.mpr ⟨_,seen,a,b,eq,(canon_wire (valid q hq).2.2 perm).symm⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Realize
