import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkCoverage
import ResidualRelativePositiveBoundaryReadyBarrierNative
import ResidualColourOrientationFeedbackNative

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open ColourApexFold (Graph adjacent Colourable Proper)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_mem region_cover region_closed region_unique regions componentQuery)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open LocalRank (Mixed)
open PhaseJoin.Cofactor
open RelativePositiveBoundary.Barrier.ReadyImage (mutex mutexRow)
open PairCut.Ordered (ordered_mem)

abbrev Color := Fin 3
abbrev Names := List Nat
abbrev Edge := Nat × Nat

def key (v : Nat) (c : Color) : Nat := 3*v+c.val
def scope (v : Nat) : Names := (List.finRange 3).map (key v)
def equation (v : Nat) : AffineEquation Nat := ⟨scope v,true⟩
def localPart (g : Graph) : CNF Nat := g.1.flatMap fun v => mutex (scope v)
def forbid (e : Edge) (c : Color) : Clause Nat := mutexRow (key e.1 c,key e.2 c)
def edgePart (e : Edge) : CNF Nat := (List.finRange 3).map (forbid e)
def exterior (g : Graph) : CNF Nat := g.2.flatMap edgePart
def state (g : Graph) : Mixed := (g.1.dedup.map equation,localPart g ++ exterior g)
def one (v : Nat) (c : Color) (n : Nat) : Bool := n == key v c

structure Frame (g : Graph) : Prop where
  vertices_unique : g.1.Nodup
  edges_scoped : ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1
  loopless : ∀ e ∈ g.2,e.1 ≠ e.2
  nonempty : g.1 ≠ []
  neighbors : ∀ v ∈ g.1,∃ x ∈ g.1,∃ y ∈ g.1,∃ z ∈ g.1,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      adjacent g v x = true ∧ adjacent g v y = true ∧ adjacent g v z = true

set_option maxHeartbeats 1900000

theorem key_eq {u v : Nat} {c d : Color} : key u c = key v d ↔ u = v ∧ c = d := by
  constructor
  · intro h
    dsimp [key] at h
    exact ⟨by omega,Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem scope_mem {v n : Nat} : n ∈ scope v ↔ ∃ c : Color,n = key v c := by
  simp [scope,eq_comm]

theorem in_scope (v : Nat) (c : Color) : key v c ∈ scope v := scope_mem.mpr ⟨c,rfl⟩

theorem scope_disjoint {u v n : Nat} (hu : n ∈ scope u) (hv : n ∈ scope v) : u = v := by
  obtain ⟨c,hy⟩ := scope_mem.mp hu
  obtain ⟨d,hz⟩ := scope_mem.mp hv
  exact (key_eq.mp (hy.symm.trans hz)).1

def SameNames (b : Names) (v : Nat) : Prop := ∀ n, n ∈ b ↔ n ∈ scope v

theorem same_names_size {b : Names} {v : Nat} (unique : b.Nodup)
    (shape : SameNames b v) : b.length ≤ 3 := by
  have size := unique.length_le_of_subset (fun n h => (shape n).mp h)
  simpa [scope] using size

private theorem affine_mem {g : Graph} {e : AffineEquation Nat} :
    e ∈ (state g).1 ↔ ∃ v ∈ g.1,e = equation v := by
  simp [state,eq_comm]

private theorem incidence_data {g : Graph} {r : Clause Nat} (hr : r ∈ LocalRank.incidence (state g).1) :
    ∃ v ∈ g.1,r = LocalRank.incidenceRow (equation v) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := affine_mem.mp he
  exact ⟨v,hv,rfl⟩

private theorem incidence_used {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    LocalRank.incidenceRow (equation v) ∈ LocalRank.incidence (state g).1 :=
  List.mem_map_of_mem (affine_mem.mpr ⟨v,hv,rfl⟩)

private theorem incidence_slot {v n : Nat} (hn : n ∈ scope v) :
    (n,true) ∈ LocalRank.incidenceRow (equation v) := List.mem_map_of_mem hn

private theorem region_has_seed {f : CNF Nat} {b : Names} (hb : b ∈ regions f) :
    ∃ n ∈ b,n ∈ f.vars := by
  have member := (TwoTerminal.SignedIncidence.Components.discover_mem.mp hb)
  obtain ⟨n,hn,rfl⟩ := Blocks.block_cases member
  exact ⟨n,(Blocks.offer_mem hn).mpr (Blocks.reach_active hn _).1,
    CNF.mem_distinctVars.mp (Blocks.mem_active.mp hn).1⟩

private theorem grow_inside {g : Graph} {v : Nat} {b : Names} (inScope : b ⊆ scope v) :
    Blocks.grow (componentQuery (LocalRank.incidence (state g).1)) b ⊆ scope v := by
  intro n hn
  rcases (Blocks.mem_grow.mp hn).2 with kept | near
  · exact inScope kept
  · obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
    obtain ⟨old,shared,hs,inside⟩ := TwoTerminal.mem_local.mp hr
    obtain ⟨w,_,rfl⟩ := incidence_data old
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hs
    have sharedScope : shared.1 ∈ scope w := congrArg Prod.fst eq ▸ hz
    have same := scope_disjoint (inScope inside) sharedScope
    subst w
    obtain ⟨t,ht,same⟩ := List.mem_map.mp lit
    have equal : t = n := congrArg Prod.fst same
    exact equal ▸ ht

private theorem offer_inside {g : Graph} {v seed : Nat} (inScope : seed ∈ scope v) (k : Nat) :
    Blocks.offer k (componentQuery (LocalRank.incidence (state g).1)) seed ⊆ scope v := by
  have inside (j : Nat) : Blocks.reach j (componentQuery (LocalRank.incidence (state g).1)) seed ⊆ scope v := by
    induction j with
    | zero => intro n hn; exact (List.mem_singleton.mp hn).symm ▸ inScope
    | succ k ih => rw [Blocks.reach_succ]; exact grow_inside ih
  intro n hn
  exact inside k (List.contains_iff_mem.mp (List.mem_filter.mp hn).2)

theorem site_layout {g : Graph} {b : Names} (hb : b ∈ (LocalRank.layout (state g)).1) :
    ∃ v ∈ g.1,SameNames b v := by
  change b ∈ regions (LocalRank.incidence (state g).1) at hb
  have member := TwoTerminal.SignedIncidence.Components.discover_mem.mp hb
  obtain ⟨seed,active,rfl⟩ := Blocks.block_cases member
  have inVars := CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp inVars
  obtain ⟨v,hv,rfl⟩ := incidence_data hr
  obtain ⟨n,hn,eq⟩ := List.mem_map.mp hl
  have equal : n = seed := congrArg Prod.fst eq
  have start : seed ∈ scope v := equal ▸ hn
  have here := TwoTerminal.SignedIncidence.Components.seed_hit active
  refine ⟨v,hv,fun w => ⟨fun hw => offer_inside start _ hw,?_⟩⟩
  intro hw
  exact region_closed hb (TwoTerminal.mem_local.mpr ⟨incidence_used hv,(seed,true),
    incidence_slot start,here⟩) (incidence_slot hw)

theorem site_cover {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    ∃ b ∈ (LocalRank.layout (state g)).1,SameNames b v := by
  obtain ⟨b,hb,inB⟩ := region_cover (CNF.mem_vars.mpr ⟨_,incidence_used hv,true,incidence_slot (in_scope v 0)⟩)
  obtain ⟨u,_,shape⟩ := site_layout hb
  have eq := scope_disjoint (in_scope v 0) ((shape _).mp inB)
  exact ⟨b,hb,eq.symm ▸ shape⟩

private theorem local_data {g : Graph} {r : Clause Nat} (hr : r ∈ localPart g) :
    ∃ v ∈ g.1,∃ x ∈ scope v,∃ y ∈ scope v,x < y ∧ r = mutexRow (x,y) := by
  obtain ⟨v,hv,part⟩ := List.mem_flatMap.mp hr
  obtain ⟨⟨x,y⟩,used,rfl⟩ := List.mem_map.mp part
  obtain ⟨hx,hy,less⟩ := ordered_mem.mp used
  exact ⟨v,hv,x,hx,y,hy,less,rfl⟩

theorem outside_data {g : Graph} {r : Clause Nat} (hr : r ∈ exterior g) :
    ∃ e ∈ g.2,∃ c : Color,r = forbid e c := by
  obtain ⟨e,he,part⟩ := List.mem_flatMap.mp hr
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp part
  exact ⟨e,he,c,rfl⟩

theorem outside_used {g : Graph} {e : Edge} (he : e ∈ g.2) (c : Color) :
    forbid e c ∈ exterior g :=
  List.mem_flatMap.mpr ⟨e,he,List.mem_map_of_mem (List.mem_finRange c)⟩

theorem thin (g : Graph) : ProjectedPins.Binary (state g).2 := by
  intro r hr
  rcases List.mem_append.mp hr with local_ | out
  · obtain ⟨v,_,x,_,y,_,_,rfl⟩ := local_data local_
    rfl
  · obtain ⟨e,_,c,rfl⟩ := outside_data out
    rfl

theorem outside_thin (g : Graph) : ProjectedPins.Binary (exterior g) :=
  fun r hr => thin g r (List.mem_append_right _ hr)

private theorem local_inside {b : Names} {v x y : Nat} (shape : SameNames b v)
    (hx : x ∈ scope v) (hy : y ∈ scope v) : LocalRank.inside b (mutexRow (x,y)) = true := by
  have bx := (shape x).mpr hx
  have by_ := (shape y).mpr hy
  simp [LocalRank.inside,mutexRow,bx,by_]

private theorem outside_not_inside {g : Graph} (good : Frame g) {e : Edge} (he : e ∈ g.2) (c : Color)
    {b : Names} {v : Nat} (shape : SameNames b v) : LocalRank.inside b (forbid e c) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have hu := LocalRank.inside_mem hit (List.mem_cons_self (a := (key e.1 c,false))
    (l := [(key e.2 c,false)]))
  have hv := LocalRank.inside_mem hit
    (List.mem_cons_of_mem (key e.1 c,false) (List.mem_singleton_self (key e.2 c,false)))
  exact good.loopless e he ((scope_disjoint (in_scope e.1 c) ((shape _).mp hu)).trans
    (scope_disjoint ((shape _).mp hv) (in_scope e.2 c)))

theorem layout_base {g : Graph} (good : Frame g) : (LocalRank.layout (state g)).2 = exterior g := by
  change ((localPart g ++ exterior g).filter (fun r => !((LocalRank.layout (state g)).1.any
    fun b => LocalRank.inside b r))) = _
  rw [List.filter_append]
  have gone : (localPart g).filter (fun r => !((LocalRank.layout (state g)).1.any
      fun b => LocalRank.inside b r)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨v,hv,x,hx,y,hy,_,rfl⟩ := local_data hr
    obtain ⟨b,hb,shape⟩ := site_cover hv
    have someSite : ((LocalRank.layout (state g)).1.any fun b => LocalRank.inside b (mutexRow (x,y))) = true :=
      List.any_eq_true.mpr ⟨b,hb,local_inside shape hx hy⟩
    simp [someSite]
  have kept : (exterior g).filter (fun r => !((LocalRank.layout (state g)).1.any
      fun b => LocalRank.inside b r)) = exterior g := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨e,he,c,rfl⟩ := outside_data hr
    rw [Bool.not_eq_true']
    apply List.any_eq_false.mpr
    intro b hb
    obtain ⟨v,_,shape⟩ := site_layout hb
    simp [outside_not_inside good he c shape]
  rw [gone,kept,List.nil_append]

theorem piece_eq {g : Graph} {b : Names} {v : Nat} (hv : v ∈ g.1) (shape : SameNames b v) :
    (LocalRank.piece (state g) b).1 = [equation v] := by
  have test {w : Nat} : LocalRank.touches b (equation w) = true ↔ w = v := by
    constructor
    · intro h
      obtain ⟨n,here,there⟩ := List.any_eq_true.mp h
      exact scope_disjoint here ((shape n).mp (List.contains_iff_mem.mp there))
    · intro eq
      subst w
      exact List.any_eq_true.mpr ⟨key v 0,in_scope v 0,List.contains_iff_mem.mpr
        ((shape _).mpr (in_scope v 0))⟩
  have members (e : AffineEquation Nat) :
      e ∈ (LocalRank.piece (state g) b).1 ↔ e = equation v := by
    change e ∈ (g.1.dedup.map equation).filter (LocalRank.touches b) ↔ _
    rw [List.mem_filter]
    constructor
    · rintro ⟨known,touch⟩
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp known
      exact congrArg equation (test.mp touch)
    · rintro rfl
      exact ⟨List.mem_map_of_mem (List.mem_dedup.mpr hv),test.mpr rfl⟩
  have nd : ((LocalRank.piece (state g) b).1).Nodup := by
    apply List.Nodup.filter
    apply (List.nodup_dedup _).map
    intro u w eq
    have keys := congrArg AffineEquation.vars eq
    change scope u = scope w at keys
    exact scope_disjoint (in_scope u 0) (keys ▸ in_scope u 0)
  have present := (members (equation v)).mpr rfl
  cases form : (LocalRank.piece (state g) b).1 with
  | nil => exact (List.not_mem_nil (form ▸ present)).elim
  | cons e rest =>
    have eq := (members e).mp (form.symm ▸ List.mem_cons_self)
    subst e
    have tailEmpty : rest = [] := by
      by_contra notEmpty
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ notEmpty
      obtain rfl := (members e).mp (form.symm ▸ List.mem_cons_of_mem _ he)
      exact (List.nodup_cons.mp (form ▸ nd)).1 he
    simp [tailEmpty]

theorem piece_binary {g : Graph} (good : Frame g) {b : Names} {v : Nat}
    (hv : v ∈ g.1) (shape : SameNames b v) : (LocalRank.piece (state g) b).2 = mutex (scope v) := by
  change ((localPart g ++ exterior g).filter _) = _
  rw [List.filter_append]
  have none : (exterior g).filter (LocalRank.inside b) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨e,he,c,rfl⟩ := outside_data hr
    simp [outside_not_inside good he c shape]
  rw [none,List.append_nil]
  unfold localPart
  rw [List.filter_flatMap]
  have choice (u : Nat) (hu : u ∈ g.1) :
      (mutex (scope u)).filter (LocalRank.inside b) = if u = v then mutex (scope v) else [] := by
    by_cases eq : u = v
    · subst u
      simp only [ite_true]
      apply List.filter_eq_self.mpr
      intro r hr
      obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp hr
      exact local_inside shape (ordered_mem.mp h).1 (ordered_mem.mp h).2.1
    · simp only [eq,ite_false]
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp hr
      intro test
      have here : (x,false) ∈ mutexRow (x,y) := List.mem_cons_self
      exact eq (scope_disjoint (ordered_mem.mp h).1 ((shape x).mp (LocalRank.inside_mem test here)))
  have nodup : g.1.Nodup := by
    exact good.vertices_unique
  rw [List.flatMap_congr choice]
  have fold (xs : List Nat) (member : v ∈ xs) (nd : xs.Nodup) :
      xs.flatMap (fun u => if u = v then mutex (scope v) else []) = mutex (scope v) := by
    induction xs with
    | nil => exact (List.not_mem_nil member).elim
    | cons u us ih =>
      by_cases eq : u = v
      · subst u
        simp only [List.flatMap_cons,ite_true]
        have no : v ∉ us := (List.nodup_cons.mp nd).1
        have empty : us.flatMap (fun u => if u = v then mutex (scope v) else []) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro u hu
          simp [show u ≠ v from fun eq => no (eq ▸ hu)]
        rw [empty,List.append_nil]
      · have hmem : v ∈ us := (List.mem_cons.mp member).resolve_left (Ne.symm eq)
        simpa [eq] using ih hmem (List.nodup_cons.mp nd).2
  exact fold _ hv nodup

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
