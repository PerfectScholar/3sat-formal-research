import ResidualWideRelativeObservedColourNative

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CNFInput

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (binaryRows boundary boundary_mem componentQuery regions region_cover region_closed region_unique region_agree)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (read read_projection read_positive_iff Phases)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem)
open PhaseJoin.Cofactor
open TwoTerminal (localRows mem_local)
open ScopeAffineSamples (visible)

set_option maxHeartbeats 1700000

def row (v : Nat) (a b c : Bool) : Clause Nat :=
  [(key v 0,a),(key v 1,b),(key v 2,c)]

def oddBlock (v : Nat) : CNF Nat :=
  [row v true true true,row v true false false,row v false true false,row v false false true]

def ternaries (g : Graph) : CNF Nat := g.1.flatMap oddBlock
def binaryPart (g : Graph) : CNF Nat := localPart g ++ exterior g
def encode (g : Graph) : CNF Nat := binaryPart g ++ ternaries g

theorem odd_exact (v : Nat) (a : Nat → Bool) : (oddBlock v).eval a = true ↔ (equation v).Holds a := by
  change (oddBlock v).eval a = true ↔
    ([a (key v 0),a (key v 1),a (key v 2)] : List Bool).sum = true
  cases x : a (key v 0) <;> cases y : a (key v 1) <;> cases z : a (key v 2) <;>
    simp [oddBlock,row,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z,Bool.zero_eq_false,Bool.add_eq_xor]

theorem row_names {v : Nat} {r : Clause Nat} (seen : r ∈ oddBlock v) :
    r.map Prod.fst = scope v := by
  simp only [oddBlock,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl <;> rfl

theorem row_size {v : Nat} {r : Clause Nat} (seen : r ∈ oddBlock v) : r.length = 3 := by
  have h := congrArg List.length (row_names seen)
  simpa [scope] using h

private theorem row_at {v n : Nat} {r : Clause Nat} (seen : r ∈ oddBlock v) (hn : n ∈ scope v) :
    ∃ l ∈ r,l.1 = n := List.mem_map.mp (row_names seen ▸ hn)

private theorem lit_in {v : Nat} {r : Clause Nat} (seen : r ∈ oddBlock v) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∈ scope v := row_names seen ▸ List.mem_map_of_mem hl

theorem binary_exact (g : Graph) : binaryRows (encode g) = binaryPart g := by
  unfold binaryRows encode
  rw [List.filter_append]
  have kept : (binaryPart g).filter (fun r => Decidable.decide (r.length ≤ 2)) = binaryPart g := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (thin g r hr)
  have drop : (ternaries g).filter (fun r => Decidable.decide (r.length ≤ 2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨v,_,seen⟩ := List.mem_flatMap.mp hr
    simp [row_size seen]
  rw [kept,drop,List.append_nil]

theorem ternary_exact (g : Graph) : ternary (encode g) = ternaries g := by
  unfold ternary encode
  rw [List.filter_append]
  have drop : (binaryPart g).filter (fun r => Decidable.decide (r.length = 3)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have h := thin g r hr
    simp [show r.length ≠ 3 by omega]
  have kept : (ternaries g).filter (fun r => Decidable.decide (r.length = 3)) = ternaries g := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨v,_,seen⟩ := List.mem_flatMap.mp hr
    simp [row_size seen]
  rw [drop,kept,List.nil_append]

theorem encode_width (g : Graph) : ∀ r ∈ encode g,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with left | right
  · exact (thin g r left).trans (by decide)
  · obtain ⟨v,_,seen⟩ := List.mem_flatMap.mp right
    simp [row_size seen]

theorem encode_exact (g : Graph) : (encode g).Satisfiable ↔ PhaseJoin.AffineClauseVolume.Satisfiable (state g) := by
  apply exists_congr
  intro a
  have parity : (ternaries g).eval a = true ↔ (state g).1.Holds a := by
    rw [CNF.eval_eq_true_iff]
    simp only [ternaries,List.forall_mem_flatMap,state,AffineSystem.Holds,List.forall_mem_map,List.mem_dedup]
    exact ⟨fun h v hv => (odd_exact v a).mp ((CNF.eval_eq_true_iff ..).mpr (h v hv)),
      fun h v hv => (CNF.eval_eq_true_iff ..).mp ((odd_exact v a).mpr (h v hv))⟩
  rw [encode,CNF.eval_append,Bool.and_eq_true,parity,and_comm]
  exact Iff.rfl

private theorem reach_inside {g : Graph} {v n : Nat} (seed : n ∈ scope v) (k : Nat) :
    Blocks.reach k (componentQuery (ternaries g)) n ⊆ scope v := by
  induction k with
  | zero => intro a ha; exact (List.mem_singleton.mp ha).symm ▸ seed
  | succ k ih =>
    intro a ha
    rw [Blocks.reach_succ] at ha
    rcases (Blocks.mem_grow.mp ha).2 with old | near
    · exact ih old
    · obtain ⟨r,hr,bit,inside⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
      obtain ⟨out,l,hl,shared⟩ := mem_local.mp hr
      obtain ⟨u,_,placed⟩ := List.mem_flatMap.mp out
      have eq := scope_disjoint (lit_in placed hl) (ih shared)
      exact eq ▸ lit_in placed inside

theorem region_owner {g : Graph} {b : Names} (hb : b ∈ regions (ternaries g)) :
    ∃ v ∈ g.1,SameNames b v := by
  obtain ⟨n,active,rfl⟩ := Blocks.block_cases (TwoTerminal.SignedIncidence.Components.discover_mem.mp hb)
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1)
  obtain ⟨v,hv,placed⟩ := List.mem_flatMap.mp hr
  have hn := lit_in placed hl
  refine ⟨v,hv,fun w => ⟨fun hw => reach_inside hn _ ((Blocks.offer_mem active).mp hw),?_⟩⟩
  intro hw
  have rd := TwoTerminal.SignedIncidence.Components.seed_hit active
  obtain ⟨l,used,read⟩ := row_at placed hw
  exact read ▸ region_closed hb (mem_local.mpr ⟨hr,(n,bit),hl,rd⟩) used

theorem region_for {g : Graph} {v : Nat} (hv : v ∈ g.1) :
    ∃ b ∈ regions (ternaries g),SameNames b v := by
  have name : key v 0 ∈ (ternaries g).vars :=
    CNF.mem_vars.mpr ⟨_,List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_self⟩,true,List.mem_cons_self⟩
  obtain ⟨b,hb,there⟩ := region_cover name
  obtain ⟨w,_,shape⟩ := region_owner hb
  have same := scope_disjoint ((shape _).mp there) (in_scope v 0)
  exact ⟨b,hb,same ▸ shape⟩

theorem local_odd {g : Graph} (good : Frame g) {v : Nat} (hv : v ∈ g.1) {b : Names}
    (shape : SameNames b v) : localRows (ternaries g) b = oddBlock v := by
  have cut (u : Nat) (r : Clause Nat) (seen : r ∈ oddBlock u) :
      TwoTerminal.touches b r = true ↔ u = v := by
    rw [TwoTerminal.touches_iff]
    constructor
    · rintro ⟨l,hl,inB⟩
      exact scope_disjoint (lit_in seen hl) ((shape _).mp inB)
    · intro eq
      subst u
      obtain ⟨l,hl,same⟩ := row_at seen (in_scope v 0)
      exact ⟨l,hl,(shape _).mpr (same.symm ▸ in_scope v 0)⟩
  unfold localRows ternaries
  rw [List.filter_flatMap]
  have block (u : Nat) (_ : u ∈ g.1) : (oddBlock u).filter (TwoTerminal.touches b) =
      if u = v then oddBlock v else [] := by
    by_cases eq : u = v
    · subst u
      simp only [ite_true]
      exact List.filter_eq_self.mpr fun r hr => (cut v r hr).mpr rfl
    · simp only [eq,ite_false]
      exact List.filter_eq_nil_iff.mpr fun r hr => fun yes => eq ((cut u r hr).mp yes)
  rw [List.flatMap_congr block]
  have select (xs : List Nat) (exists_ : v ∈ xs) (nd : xs.Nodup) :
      xs.flatMap (fun u => if u = v then oddBlock v else []) = oddBlock v := by
    induction xs with
    | nil => exact (List.not_mem_nil exists_).elim
    | cons u us ih =>
      by_cases same : u = v
      · subst u
        have notThere := (List.nodup_cons.mp nd).1
        have empty : us.flatMap (fun u => if u = v then oddBlock v else []) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro w hw
          simp [show w ≠ v from fun eq => notThere (eq ▸ hw)]
        simp [empty]
      · simpa [same] using ih ((List.mem_cons.mp exists_).resolve_left (Ne.symm same)) (List.nodup_cons.mp nd).2
  exact select _ hv good.vertices_unique

private theorem choose_odd (v : Nat) : ∃ xs, SourceBackdoor.choose (oddBlock v) = some xs := by
  cases chosen : SourceBackdoor.choose (oddBlock v) with
  | some xs => exact ⟨xs,rfl⟩
  | none =>
    have absent := SourceBackdoor.search_none_iff (SourceBackdoor.supports (oddBlock v))
      (SourceBackdoor.budget (oddBlock v))
    have bad := absent.mp chosen
    have size : [key v 0].length ≤ SourceBackdoor.budget (oddBlock v) := by
      change 1 ≤ Nat.log 2 5
      decide
    exact (bad ⟨[key v 0],(fun xs hx => by
      obtain ⟨r,hr,_,eq⟩ := SourceBackdoor.supports_mem.mp hx
      rw [← eq,row_names hr]
      exact ⟨key v 0,in_scope v 0,List.mem_cons_self⟩),size⟩).elim

private theorem local_binary_lower {g : Graph} {v : Nat} (present : v ∈ g.1) : 3 ≤ (binaryPart g).length := by
  have row (i j : Color) (lt : i.val < j.val) :
      RelativePositiveBoundary.Barrier.ReadyImage.mutexRow (key v i,key v j) ∈ binaryPart g :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,present,List.mem_map_of_mem
      (PairCut.Ordered.ordered_mem.mpr ⟨in_scope v i,in_scope v j,by simp [key]; omega⟩)⟩)
  let x := RelativePositiveBoundary.Barrier.ReadyImage.mutexRow (key v 0,key v 1)
  let y := RelativePositiveBoundary.Barrier.ReadyImage.mutexRow (key v 0,key v 2)
  let z := RelativePositiveBoundary.Barrier.ReadyImage.mutexRow (key v 1,key v 2)
  have distinct : [x,y,z].Nodup := by
    simp [x,y,z,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow,key_eq]
  exact distinct.length_le_of_subset (l₂ := binaryPart g) (fun r hr => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact row 0 1 (by decide)
    · exact row 0 2 (by decide)
    · exact row 1 2 (by decide))

theorem full_boundary {g : Graph} (good : Frame g) {v : Nat} (hv : v ∈ g.1) {b : Names}
    (shape : SameNames b v) : boundary (binaryPart g).distinctVars b = b := by
  apply List.filter_eq_self.mpr
  intro n hn
  obtain ⟨c,rfl⟩ := scope_mem.mp ((shape n).mp hn)
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (keys_in_exterior good hv c))
  exact List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ hr,bit,hl⟩))

private theorem phase_read {g : Graph} {v : Nat} (hv : v ∈ g.1) {b : Names}
    (shape : SameNames b v) (nd : b.Nodup) :
    ∃ table, read (budget (binaryPart g) (oddBlock v)) (binaryPart g) (oddBlock v) b = some table := by
  have fits : (ProjectedPins.projection (binaryPart g) b).length ≤ budget (binaryPart g) (oddBlock v) := by
    apply (ProjectedPins.projection_length_le ..).trans
    apply (Nat.pow_le_pow_right (by decide) (same_names_size nd shape)).trans
    have lower := local_binary_lower hv
    change 8 ≤ (binaryPart g).length + 4 + 1
    omega
  obtain ⟨xs,choose⟩ := choose_odd v
  have ran : ProjectedPins.run (binaryPart g,budget (binaryPart g) (oddBlock v)) b =
      some (ProjectedPins.projection (binaryPart g) b) := ProjectedPins.run_complete (thin g) fits
  let phases := ProjectedPins.projection (binaryPart g) b
  refine ⟨(phases,SourceTorso.Context.select phases
    (SourceTorso.bodies (oddBlock v) (SourceTorso.interior b xs))),?_⟩
  rw [SourceTorso.Context.read,ran,Option.bind_some,choose,Option.map_some]

private theorem phase_parity {g : Graph} {v : Nat} {b : Names} (shape : SameNames b v)
    (nd : b.Nodup) {table : Phases × Phases}
    (listed : read (budget (binaryPart g) (oddBlock v)) (binaryPart g) (oddBlock v) b = some table)
    {a : Nat → Bool} (base : (binaryPart g).eval a = true) :
    stamp b a ∈ table.2 ↔ (equation v).Holds a := by
  change (b.map fun n => (n,a n)) ∈ table.2 ↔ _
  rw [read_positive_iff listed (thin g) (fun _ h => (row_size h).le) nd base]
  refine ⟨fun ⟨w,fit,agree⟩ => ?_,fun h => ⟨a,(odd_exact ..).mpr h,fun _ _ => rfl⟩⟩
  have yes := (odd_exact v w).mp fit
  have copy : (scope v).map w = (scope v).map a :=
    List.map_congr_left fun n hn => agree n ((shape n).mpr hn)
  unfold equation AffineEquation.Holds at yes ⊢
  rwa [copy] at yes

private def liftedEquation (v : Nat) : AffineEquation Nat := ⟨(scope v).map visible,true⟩

private theorem parity_projects {v : Nat} {b : Names} (shape : SameNames b v) (a : Nat → Bool) :
    Projects b [liftedEquation v] a ↔ (equation v).Holds a := by
  constructor
  · rintro ⟨w,laws,agree⟩
    have yes := laws _ List.mem_cons_self
    unfold liftedEquation AffineEquation.Holds at yes
    have copy : ((scope v).map visible).map w = (scope v).map a := by
      rw [List.map_map]
      exact List.map_congr_left fun n hn => agree n ((shape n).mpr hn)
    rwa [copy] at yes
  · intro fit
    let w (n : Nat) := a (n/2)
    have readback (n : Nat) : w (visible n) = a n := by simp [w,visible]
    refine ⟨w,fun e he => ?_,fun n _ => readback n⟩
    obtain rfl := List.mem_singleton.mp he
    unfold liftedEquation AffineEquation.Holds
    rw [List.map_map]
    exact (congrArg List.sum (List.map_congr_left fun n _ => readback n)).trans fit

private theorem inspect_found {g : Graph} {v : Nat} (hv : v ∈ g.1) {b : Names}
    (shape : SameNames b v) (nd : b.Nodup) : ∃ t,
    SourceTorso.Context.Affine.inspect (binaryPart g) (oddBlock v) b = some t := by
  obtain ⟨table,listed⟩ := phase_read hv shape nd
  have recognized : (SourceTorso.Context.Affine.inspect (binaryPart g) (oddBlock v) b).isSome = true := by
    apply (inspect_iff_affine listed (thin g)).mpr
    refine ⟨[liftedEquation v],fun a allowed => (parity_projects shape a).trans ?_⟩
    have projection := (read_projection listed (thin g)).1
    obtain ⟨w,base,eq⟩ := (ProjectedPins.projection_exact (thin g) b _).mp (projection ▸ allowed)
    change stamp b a = stamp b w at eq
    have same (n : Nat) (hn : n ∈ b) : a n = w n := by
      have used : (n,a n) ∈ stamp b w := eq ▸ List.mem_map_of_mem (f := fun p => (p,a p)) hn
      obtain ⟨m,_,equal⟩ := List.mem_map.mp used
      have keySame : m = n := congrArg Prod.fst equal
      subst m
      exact (congrArg Prod.snd equal).symm
    rw [eq,phase_parity shape nd listed base]
    exact Iff.of_eq (congrArg (fun xs : List Bool => xs.sum = true)
      (List.map_congr_left fun n hn => same n ((shape n).mpr hn)))
  exact Option.isSome_iff_exists.mp recognized

def siteTables (g : Graph) : List (Option ScopeTable) :=
  build (binaryPart g) (ternaries g) (binaryPart g).distinctVars

theorem site_tables_total {g : Graph} (good : Frame g) : (siteTables g).all Option.isSome = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,shape⟩ := region_owner hb
  apply Option.isSome_iff_exists.mpr
  simpa only [packet,local_odd good hv shape,full_boundary good hv shape] using
    inspect_found hv shape (region_unique hb)

def tables (g : Graph) : List ScopeTable := (siteTables g).filterMap id

def compiled (g : Graph) : LocalRank.Mixed :=
  (ScopeAffineSamples.board (tables g),(binaryPart g).relabel visible)

theorem compile_hit {g : Graph} (good : Frame g) : SourceTorso.Context.Affine.compile (encode g) = some (compiled g) := by
  unfold SourceTorso.Context.Affine.compile
  rw [ite_eq_left ((SourceBackdoor.narrow_iff _).mpr (encode_width g)),binary_exact,ternary_exact]
  change finish (binaryPart g) (siteTables g) = _
  simp only [finish,site_tables_total good,ite_true,compiled,tables]

private theorem singleton_mutex (n : Nat) {x y : Nat} (apart : x ≠ y) :
    (RelativePositiveBoundary.Barrier.ReadyImage.mutexRow (x,y)).eval (fun k => k == n) = true := by
  by_cases hx : x = n
  · have hy : y ≠ n := fun h => apart (hx.trans h.symm)
    simp [RelativePositiveBoundary.Barrier.ReadyImage.mutexRow,Clause.eval_cons,Literal.eval,hy]
  · simp [RelativePositiveBoundary.Barrier.ReadyImage.mutexRow,Clause.eval_cons,Literal.eval,hx]

theorem single_binary {g : Graph} (good : Frame g) (v : Nat) (c : Color) :
    (binaryPart g).eval (one v c) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with inside | outside
  · obtain ⟨u,_,loc⟩ := List.mem_flatMap.mp inside
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp loc
    exact singleton_mutex _ (ne_of_lt (PairCut.Ordered.ordered_mem.mp hp).2.2)
  · obtain ⟨e,he,d,rfl⟩ := outside_data outside
    exact singleton_mutex _ (fun eq => good.loopless e he (key_eq.mp eq).1)

theorem packet_rows {g : Graph} (good : Frame g) {b : Names} (hb : b ∈ regions (ternaries g))
    {t : ScopeTable}
    (wrote : packet (binaryPart g) (ternaries g) (binaryPart g).distinctVars b = some t) :
    ∃ v ∈ g.1, SameNames b v ∧ t.1 = b ∧
      ∀ word, word ∈ t.2 ↔ ∃ c : Color,word = b.map (one v c) := by
  obtain ⟨v,hv,shape⟩ := region_owner hb
  have nd := region_unique hb
  simp only [packet,local_odd good hv shape,full_boundary good hv shape] at wrote
  obtain ⟨table,listed,checked⟩ := inspect_data wrote
  obtain ⟨rfl,_⟩ := check_data checked
  have projection := read_projection listed (thin g)
  refine ⟨v,hv,shape,rfl,fun word => ?_⟩
  constructor
  · intro used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    obtain ⟨a,base,rfl⟩ := (ProjectedPins.projection_exact (thin g) b _).mp (projection.1 ▸ projection.2.2 hp)
    have odd := (phase_parity shape nd listed base).mp hp
    have inside : (RelativePositiveBoundary.Barrier.ReadyImage.mutex (scope v)).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp base r
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,hr⟩))
    have fits : LocalRank.Extends (LocalRank.piece (state g) b) b a := by
      unfold LocalRank.Extends
      rw [piece_eq hv shape,piece_binary good hv shape]
      exact ⟨a,fun e he => (List.mem_singleton.mp he).symm ▸ odd,inside,fun _ _ => rfl⟩
    obtain ⟨c,agree⟩ := (piece_one good hv shape a).mp fits
    exact ⟨c,by
      change (b.map fun n => (n,a n)).map Prod.snd = _
      rw [List.map_map]
      exact List.map_congr_left agree⟩
  · rintro ⟨c,rfl⟩
    have fits := (piece_one good hv shape (one v c)).mpr ⟨c,fun _ _ => rfl⟩
    unfold LocalRank.Extends at fits
    rw [piece_eq hv shape] at fits
    obtain ⟨a,model,_,same⟩ := fits
    have eq : (scope v).map a = (scope v).map (one v c) :=
      List.map_congr_left fun n hn => same n ((shape n).mpr hn)
    have odd := model (equation v) List.mem_cons_self
    unfold equation AffineEquation.Holds at odd
    rw [eq] at odd
    have yes := (phase_parity shape nd listed (single_binary good v c)).mpr odd
    exact List.mem_map.mpr ⟨_,yes,by simp [SourceTorso.Context.Affine.stamp,List.map_map,Function.comp_def]⟩

theorem table_region {g : Graph} (good : Frame g) {t : ScopeTable} (hit : t ∈ tables g) :
    t.1 ∈ regions (ternaries g) ∧
      packet (binaryPart g) (ternaries g) (binaryPart g).distinctVars t.1 = some t := by
  obtain ⟨p,placed,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp placed
  obtain ⟨_,_,_,rfl,_⟩ := packet_rows good hb eq
  exact ⟨hb,eq⟩

theorem table_scopes {g : Graph} (good : Frame g) :
    (tables g).map Prod.fst = regions (ternaries g) := by
  let publish := packet (binaryPart g) (ternaries g) (binaryPart g).distinctVars
  change (((regions (ternaries g)).map publish).filterMap id).map Prod.fst = _
  have publishAt (b : Names) (hb : b ∈ regions (ternaries g)) :
      ∃ t, publish b = some t ∧ t.1 = b := by
    have found := List.all_eq_true.mp (site_tables_total good) (publish b) (List.mem_map_of_mem hb)
    obtain ⟨t,printed⟩ := Option.isSome_iff_exists.mp found
    exact ⟨t,printed,(packet_rows good hb printed).choose_spec.2.2.1⟩
  have clean (bs : List Names) (inRegions : bs ⊆ regions (ternaries g)) :
      ((bs.map publish).filterMap id).map Prod.fst = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      obtain ⟨t,printed,scopeEq⟩ := publishAt b (inRegions List.mem_cons_self)
      rw [List.map_cons,printed]
      change t.1 :: ((bs.map publish).filterMap id).map Prod.fst = b :: bs
      rw [scopeEq,ih (fun _ h => inRegions (List.mem_cons_of_mem _ h))]
  exact clean _ (fun _ h => h)

open ScopeAffineSamples (block board coefficient equationAt positions)

def support (t : ScopeTable) (i : Nat) : Names :=
  t.1.map visible ++ (positions t (fun _ => true)).map (coefficient i)

theorem vars_in_support {t : ScopeTable} {i : Nat} {e : AffineEquation Nat}
    (he : e ∈ block t i) : e.vars ⊆ support t i := by
  intro x hx
  rcases List.mem_cons.mp he with rfl | readout
  · exact List.mem_append_right _ hx
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp readout
    rcases List.mem_cons.mp hx with rfl | encoded
    · exact List.mem_append_left _ (List.mem_map_of_mem hv)
    · obtain ⟨j,accepted,rfl⟩ := List.mem_map.mp encoded
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp accepted
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨(List.mem_filter.mp hp).1,rfl⟩)))

theorem visible_eq {x y : Nat} (h : visible x = visible y) : x = y := by
  unfold visible at h
  omega

theorem visible_ne_coefficient (x i j : Nat) : visible x ≠ coefficient i j := by
  unfold visible coefficient
  omega

private theorem coefficient_index {i j k l : Nat} (h : coefficient i j = coefficient k l) : i = k := by
  unfold coefficient at h
  have pairEq : Nat.pair i j = Nat.pair k l := by omega
  simpa only [Nat.unpair_pair] using congrArg (fun p => (Nat.unpair p).1) pairEq

private theorem index_lt {g : Graph} {t : ScopeTable} {i : Nat}
    (hi : (t,i) ∈ (tables g).zipIdx) : i < (tables g).length := by
  exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hi)).choose

theorem support_apart {g : Graph} (good : Frame g) {t u : ScopeTable} {i j v : Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) (hu : (u,j) ∈ (tables g).zipIdx)
    (x : v ∈ support t i) (y : v ∈ support u j) : i = j := by
  rcases List.mem_append.mp x with ev | od <;> rcases List.mem_append.mp y with ev' | od'
  · obtain ⟨n,hn,defs⟩ := List.mem_map.mp ev
    obtain ⟨m,hm,other⟩ := List.mem_map.mp ev'
    have same := visible_eq (defs.trans other.symm)
    subst m
    have bt := (table_region good (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp ht))).1
    have bu := (table_region good (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hu))).1
    have scopeEq := region_agree bt bu hn hm
    have nd : ((tables g).map Prod.fst).Nodup := by
      rw [table_scopes good]
      exact TwoTerminal.SignedIncidence.Components.discover_nodup _
    have first := congrArg (Option.map Prod.fst) (List.mk_mem_zipIdx_iff_getElem?.mp ht)
    have second := congrArg (Option.map Prod.fst) (List.mk_mem_zipIdx_iff_getElem?.mp hu)
    rw [← List.getElem?_map,Option.map_some] at first second
    have lt : i < ((tables g).map Prod.fst).length := by simpa using index_lt ht
    exact (List.Nodup.getElem?_inj lt nd).mp (first.trans (scopeEq ▸ second.symm))
  · obtain ⟨n,_,h⟩ := List.mem_map.mp ev
    obtain ⟨k,_,e⟩ := List.mem_map.mp od'
    exact (visible_ne_coefficient n j k (h.trans e.symm)).elim
  · obtain ⟨k,_,e⟩ := List.mem_map.mp od
    obtain ⟨n,_,h⟩ := List.mem_map.mp ev'
    exact (visible_ne_coefficient n i k (h.trans e.symm)).elim
  · obtain ⟨k,_,h⟩ := List.mem_map.mp od
    obtain ⟨l,_,e⟩ := List.mem_map.mp od'
    exact coefficient_index (h.trans e.symm)

theorem entry_unique {g : Graph} {t u : ScopeTable} {i : Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) (hu : (u,i) ∈ (tables g).zipIdx) : t = u :=
  Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp ht).symm.trans
    (List.mk_mem_zipIdx_iff_getElem?.mp hu))

theorem compiled_row {g : Graph} {r : Clause Nat} (hr : r ∈ LocalRank.incidence (compiled g).1) :
    ∃ t i, (t,i) ∈ (tables g).zipIdx ∧ ∀ l ∈ r, l.1 ∈ support t i := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨t,i⟩,idx,used⟩ := List.mem_flatMap.mp he
  refine ⟨t,i,idx,fun l hl => ?_⟩
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
  exact vars_in_support used hn

private theorem compiled_reach {g : Graph} (good : Frame g) {t : ScopeTable} {i n : Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) (seed : n ∈ support t i) (k : Nat) :
    Blocks.reach k (componentQuery (LocalRank.incidence (compiled g).1)) n ⊆ support t i := by
  induction k with
  | zero => intro a ha; exact (List.mem_singleton.mp ha).symm ▸ seed
  | succ k ih =>
    intro a ha
    rw [Blocks.reach_succ] at ha
    rcases (Blocks.mem_grow.mp ha).2 with prev | near
    · exact ih prev
    · obtain ⟨r,hr,bit,inside⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
      obtain ⟨out,l,hl,shared⟩ := mem_local.mp hr
      obtain ⟨u,j,hu,atSupport⟩ := compiled_row out
      have eq := support_apart good ht hu (ih shared) (atSupport l hl)
      subst j
      exact (entry_unique hu ht) ▸ atSupport (a,bit) inside

attribute [local irreducible] compiled tables in
theorem compiled_site {g : Graph} (good : Frame g) {b : Names}
    (hb : b ∈ (LocalRank.layout (compiled g)).1) :
    ∃ t i, (t,i) ∈ (tables g).zipIdx ∧ b ⊆ support t i := by
  change b ∈ regions (LocalRank.incidence (compiled g).1) at hb
  obtain ⟨n,active,rfl⟩ := Blocks.block_cases (TwoTerminal.SignedIncidence.Components.discover_mem.mp hb)
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1)
  obtain ⟨t,i,ht,onSupport⟩ := compiled_row hr
  have hn : n ∈ support t i := onSupport (n,bit) hl
  refine ⟨t,i,ht,?_⟩
  intro x hx
  exact compiled_reach good ht hn _ ((Blocks.offer_mem active).mp hx)

private theorem flatMap_one {α β : Type} [DecidableEq α] (ys : List β) (p : α)
    {xs : List α} (nd : xs.Nodup) (hp : p ∈ xs) :
    (xs.flatMap (fun x => if x = p then ys else [])) = ys := by
  induction xs with
  | nil => exact (List.not_mem_nil hp).elim
  | cons x xs ih =>
    by_cases eq : x = p
    · subst x
      have empty : xs.flatMap (fun y => if y = p then ys else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro y hy
        simp [show y ≠ p from fun h => (List.nodup_cons.mp nd).1 (h ▸ hy)]
      simp [empty]
    · simpa [eq] using ih (List.nodup_cons.mp nd).2 ((List.mem_cons.mp hp).resolve_left (Ne.symm eq))

theorem compiled_piece_filter {g : Graph} (good : Frame g) {b : Names} {t : ScopeTable} {i : Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) (owns : b ⊆ support t i) :
    (LocalRank.piece (compiled g) b).1 = (block t i).filter (LocalRank.touches b) := by
  change ((tables g).zipIdx.flatMap fun (u,j) => block u j).filter (LocalRank.touches b) = _
  rw [List.filter_flatMap]
  have separate (p : ScopeTable × Nat) (hp : p ∈ (tables g).zipIdx) :
      (block p.1 p.2).filter (LocalRank.touches b) =
        if p = (t,i) then (block t i).filter (LocalRank.touches b) else [] := by
    by_cases eq : p = (t,i)
    · simp [eq]
    · rw [ite_eq_right eq]
      apply List.filter_eq_nil_iff.mpr
      intro e he hit
      obtain ⟨x,hx,inB⟩ := List.any_eq_true.mp hit
      have j := support_apart good hp ht (vars_in_support he hx) (owns (List.contains_iff_mem.mp inB))
      obtain ⟨u,k⟩ := p
      change k = i at j
      subst k
      exact eq (congrArg (fun q => (q,i)) (entry_unique hp ht))
  have nd : ((tables g).zipIdx).Nodup := List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd _)
  rw [List.flatMap_congr separate,flatMap_one _ _ nd ht]

theorem compiled_piece_cap {g : Graph} (good : Frame g) {b : Names}
    (hb : b ∈ (LocalRank.layout (compiled g)).1) :
    (LocalRank.piece (compiled g) b).1.length ≤ 4 := by
  obtain ⟨t,i,ht,owns⟩ := compiled_site good hb
  have size : t.1.length ≤ 3 := by
    have local_ := (table_region good (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp ht))).1
    obtain ⟨v,_,shape⟩ := region_owner local_
    exact same_names_size (region_unique local_) shape
  rw [compiled_piece_filter good ht owns]
  exact (List.length_filter_le _ _).trans (by simp [block]; omega)

attribute [local irreducible] compiled tables in
theorem compiled_boundary_cap {g : Graph} (good : Frame g) {b : Names}
    (hb : b ∈ (LocalRank.layout (compiled g)).1) :
    (boundary (LocalRank.layout (compiled g)).2.distinctVars b).length ≤ 3 := by
  obtain ⟨t,i,ht,owns⟩ := compiled_site good hb
  have local_ := (table_region good (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp ht))).1
  obtain ⟨v,_,shape⟩ := region_owner local_
  have regional : b ∈ regions (LocalRank.incidence (compiled g).1) := hb
  have nd : (boundary (LocalRank.layout (compiled g)).2.distinctVars b).Nodup :=
    (region_unique regional).filter _
  have contained : boundary (LocalRank.layout (compiled g)).2.distinctVars b ⊆ t.1.map visible := by
    intro n hn
    obtain ⟨inB,global⟩ := boundary_mem.mp hn
    rcases List.mem_append.mp (owns inB) with ev | od
    · exact ev
    · obtain ⟨k,_,code⟩ := List.mem_map.mp od
      obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp global)
      have original : r ∈ (compiled g).2 := (LocalRank.mem_cross.mp hr).1
      have used : n ∈ ((binaryPart g).relabel visible).vars :=
        CNF.mem_vars.mpr ⟨r,by unfold compiled at original; exact original,bit,lit⟩
      rw [CNF.vars_relabel] at used
      obtain ⟨x,_,source⟩ := List.mem_map.mp used
      exact (visible_ne_coefficient x i k (source.trans code.symm)).elim
  have size : (t.1.map visible).length ≤ 3 := by
    rw [List.length_map]
    exact same_names_size (region_unique local_) shape
  exact (nd.length_le_of_subset contained).trans size

theorem compiled_thin (g : Graph) : ProjectedPins.Binary (compiled g).2 := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simpa using thin g q hq

theorem compiled_affine_live {g : Graph} (good : Frame g) : XORSAT.Satisfiable (compiled g).1 := by
  let assignment (n : Nat) : Bool := n % 3 == 0
  have each : ∀ t ∈ tables g,ScopeAffineSamples.AffineReads t assignment := by
    intro t ht
    obtain ⟨inRegions,wrote⟩ := table_region good ht
    obtain ⟨v,_,same,_,words⟩ := packet_rows good inRegions wrote
    have fit (n : Nat) (hn : n ∈ t.1) : assignment n = one v 0 n := by
      obtain ⟨c,rfl⟩ := scope_mem.mp ((same n).mp hn)
      have sameColor : (key v c == key v 0) = (c == 0) := by
        apply Bool.eq_iff_iff.mpr
        simp [key_eq]
      change (key v c % 3 == 0) = (key v c == key v 0)
      rw [sameColor]
      fin_cases c <;> simp [key]
    have rowIn := (words (t.1.map (one v 0))).mpr ⟨0,rfl⟩
    exact (ScopeAffineSamples.affineReads_congr fun n hn =>
      (stamp_value hn).trans (fit n hn).symm).mp (ScopeAffineSamples.row_affine rowIn)
  obtain ⟨a,holds,_⟩ := (ScopeAffineSamples.board_exact (tables g) assignment).mpr each
  exact ⟨a,holds⟩

theorem compiled_collects {g : Graph} (good : Frame g) :
    ∃ b, LocalRank.Tables.collect 4 8 (compiled g) = some b :=
  LocalRank.Tables.collect_complete (w := 3) (compiled_thin g) (by decide)
    (fun _ => compiled_piece_cap good) (fun _ => compiled_boundary_cap good)

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev G := encPair (encList N) (encList (encPair N N))
private abbrev M := encPair XORSAT.encoding C

theorem row_poly (a b c : Bool) : ComputableInPolyTime (fun v => row v a b c) N R :=
  cons' ((key_poly 0).prod (const (encOut := B) a))
    (cons' ((key_poly 1).prod (const (encOut := B) b))
      (cons' ((key_poly 2).prod (const (encOut := B) c)) (const (encOut := R) [])))

theorem odd_block_poly : ComputableInPolyTime oddBlock N C :=
  cons' (row_poly true true true) (cons' (row_poly true false false)
    (cons' (row_poly false true false) (cons' (row_poly false false true) (const []))))

theorem encode_poly : ComputableInPolyTime encode G C := by
  have triples : ComputableInPolyTime ternaries G C :=
    flatMapWithInput (f := fun (_ : Graph) v => oddBlock v) (fst (encList N) (encList (encPair N N)))
      (odd_block_poly.comp (snd G N))
  exact listAppend' (listAppend' local_part_poly exterior_poly) triples

def raw (f : CNF Nat) : CNF Nat := encode (attackGraph f)

theorem raw_poly : ComputableInPolyTime raw C C :=
  encode_poly.comp (padded_poly.comp (ColourApexFold.SquareParityPadding.fromStandard_poly.comp
    SAT.computableInPolyTime_toThreeColoring))

theorem raw_exact (f : CNF Nat) : (raw f).Satisfiable ↔ f.Satisfiable :=
  (encode_exact _).trans (source_exact f)

theorem raw_hit (f : CNF Nat) :
    SourceTorso.Context.Affine.compile (raw f) = some (compiled (attackGraph f)) :=
  compile_hit (attack_graph_frame f)

def compiledAttack (f : CNF Nat) : LocalRank.Mixed :=
  (SourceTorso.Context.Affine.compile (raw f)).getD ([],[])

attribute [local irreducible] ComputableInPolyTime encPair encList SourceTorso.Context.Affine.compile raw in
theorem compiled_attack_poly : ComputableInPolyTime compiledAttack C M := by
  have nativeCompile : ComputableInPolyTime SourceTorso.Context.Affine.compile C (encOption M) :=
    SourceTorso.Context.Affine.compile_poly
  have pipeline : ComputableInPolyTime (fun f => SourceTorso.Context.Affine.compile (raw f)) C (encOption M) :=
    nativeCompile.comp raw_poly
  change ComputableInPolyTime (fun f => (SourceTorso.Context.Affine.compile (raw f)).getD ([],[])) C M
  exact optionGetDWithInput pipeline (const (encOut := M) ([],[]))

theorem compiled_attack_hit (f : CNF Nat) : compiledAttack f = compiled (attackGraph f) := by
  simp [compiledAttack,raw_hit]

theorem compiled_attack_exact (f : CNF Nat) :
    PhaseJoin.AffineClauseVolume.Satisfiable (compiledAttack f) ↔ f.Satisfiable := by
  rw [compiled_attack_hit]
  exact (compile_exact (raw_hit f)).trans (raw_exact f)

def CompilerImageSAT : Set LocalRank.Mixed :=
  {s | (∃ f, (∀ r ∈ f,r.length ≤ 3) ∧ SourceTorso.Context.Affine.compile f = some s) ∧
    PhaseJoin.AffineClauseVolume.Satisfiable s}

theorem compiler_image_sat_hard : NPHard M CompilerImageSAT := by
  refine CookLevin.SAT_npComplete.2.trans ⟨compiledAttack,compiled_attack_poly,fun f => ?_⟩
  have hit : ∃ g, (∀ r ∈ g,r.length ≤ 3) ∧
      SourceTorso.Context.Affine.compile g = some (compiledAttack f) :=
    ⟨raw f,encode_width _,(raw_hit f).trans (congrArg some (compiled_attack_hit f).symm)⟩
  exact mem_SAT.trans ((and_iff_right hit).trans (compiled_attack_exact f)).symm

private abbrev T := encPair C (encList (encPair (encList N) (encPair C C)))

def observedRaw (f : CNF Nat) : Entry.Exterior.Batch :=
  (LocalRank.Tables.collect 4 8 (compiledAttack f)).getD ([],[])

theorem observed_raw_hit (f : CNF Nat) :
    LocalRank.Tables.collect 4 8 (compiledAttack f) = some (observedRaw f) := by
  obtain ⟨b,hit⟩ := compiled_collects (attack_graph_frame f)
  rw [← compiled_attack_hit] at hit
  simp [observedRaw,hit]

attribute [local irreducible] ComputableInPolyTime encPair encList compiledAttack LocalRank.Tables.collect in
theorem observed_raw_poly : ComputableInPolyTime observedRaw C T := by
  have observe : ComputableInPolyTime (fun f => LocalRank.Tables.collect 4 8 (compiledAttack f)) C (encOption T) :=
    (LocalRank.Tables.collect_poly 4 8).comp compiled_attack_poly
  change ComputableInPolyTime (fun f => (LocalRank.Tables.collect 4 8 (compiledAttack f)).getD ([],[])) C T
  exact optionGetDWithInput observe (const (encOut := T) ([],[]))

theorem observed_raw_exact (f : CNF Nat) :
    (∃ a,Entry.Exterior.Model (observedRaw f) a) ↔ f.Satisfiable :=
  (LocalRank.Tables.collect_spec (observed_raw_hit f)).2.trans (compiled_attack_exact f)

def CompilerObserved (b : Entry.Exterior.Batch) : Prop :=
  ∃ f s, (∀ r ∈ f,r.length ≤ 3) ∧ SourceTorso.Context.Affine.compile f = some s ∧
    LocalRank.Tables.collect 4 8 s = some b

theorem observed_raw_image (f : CNF Nat) : CompilerObserved (observedRaw f) :=
  ⟨raw f,compiledAttack f,encode_width _,(raw_hit f).trans (congrArg some (compiled_attack_hit f).symm),
    observed_raw_hit f⟩

theorem compiler_observed_sat_hard : NPHard T {b | CompilerObserved b ∧ ∃ a,Entry.Exterior.Model b a} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨observedRaw,observed_raw_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (observed_raw_image f)).trans (observed_raw_exact f)).symm

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CNFInput
