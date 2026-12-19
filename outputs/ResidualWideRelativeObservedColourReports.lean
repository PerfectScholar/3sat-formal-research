import ResidualWideRelativeObservedColourLayout

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity (XORSAT)
open ColourApexFold (Graph adjacent Proper Colourable)
open Entry.Exterior (Batch Report)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_mem region_unique regions)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open RelativePositiveBoundary.Barrier.ReadyImage (mutex mutexRow)
open PairCut.Ordered (ordered_mem)
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 1900000

theorem adjacent_iff (g : Graph) (v w : Nat) :
    adjacent g v w = true ↔ (v,w) ∈ g.2 ∨ (w,v) ∈ g.2 := by
  simp [adjacent]

theorem keys_in_exterior {g : Graph} (good : Frame g) {v : Nat} (hv : v ∈ g.1) (c : Color) :
    key v c ∈ (exterior g).distinctVars := by
  obtain ⟨w,_,_,_,_,_,_,_,_,linked,_,_⟩ := good.neighbors v hv
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  rcases (adjacent_iff g v w).mp linked with right | left
  · exact ⟨_,outside_used right c,false,List.mem_cons_self⟩
  · exact ⟨_,outside_used left c,false,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem boundary_full {g : Graph} (good : Frame g) {b : Names} {v : Nat} (hv : v ∈ g.1)
    (shape : SameNames b v) : boundary (LocalRank.layout (state g)).2.distinctVars b = b := by
  apply List.filter_eq_self.mpr
  intro n hn
  obtain ⟨c,rfl⟩ := scope_mem.mp ((shape n).mp hn)
  exact List.contains_iff_mem.mpr (layout_base good ▸ keys_in_exterior good hv c)

private theorem at_most_one {v : Nat} {a : Nat → Bool} (fit : (mutex (scope v)).eval a = true)
    {c d : Color} (hc : a (key v c) = true) (hd : a (key v d) = true) : c = d := by
  have impossible (x y : Nat) (hx : x ∈ scope v) (hy : y ∈ scope v) (lt : x < y)
      (oneX : a x = true) (oneY : a y = true) : False := by
    have used : mutexRow (x,y) ∈ mutex (scope v) :=
      List.mem_map_of_mem (ordered_mem.mpr ⟨hx,hy,lt⟩)
    have row := (CNF.eval_eq_true_iff ..).mp fit _ used
    simp [mutexRow,Clause.eval_cons,Literal.eval,oneX,oneY] at row
  rcases lt_trichotomy (key v c) (key v d) with l | eq | r
  · exact (impossible _ _ (in_scope v c) (in_scope v d) l hc hd).elim
  · exact (key_eq.mp eq).2
  · exact (impossible _ _ (in_scope v d) (in_scope v c) r hd hc).elim

private theorem parity_has_true {v : Nat} {a : Nat → Bool} (odd : (equation v).Holds a) :
    ∃ c : Color,a (key v c) = true := by
  by_contra absent
  have no (c : Color) : a (key v c) = false := Bool.eq_false_iff.mpr fun h => absent ⟨c,h⟩
  change ([a (key v 0),a (key v 1),a (key v 2)] : List Bool).sum = true at odd
  simp [no,Bool.zero_eq_false,Bool.add_eq_xor] at odd

private theorem one_parity (v : Nat) (c : Color) : (equation v).Holds (one v c) := by
  change ([one v c (key v 0),one v c (key v 1),one v c (key v 2)] : List Bool).sum = true
  have same (i j : Color) : (key v i == key v j) = (i == j) := by
    apply Bool.eq_iff_iff.mpr
    simp [key_eq]
  simp only [one,same]
  fin_cases c <;> rfl

private theorem one_mutex (v : Nat) (c : Color) : (mutex (scope v)).eval (one v c) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp hr
  have lt := (ordered_mem.mp h).2.2
  by_cases same : x = key v c
  · have other : y ≠ key v c := by omega
    simp [mutexRow,Clause.eval_cons,Literal.eval,one,other]
  · simp [mutexRow,Clause.eval_cons,Literal.eval,one,same]

theorem scoped_state_models {g : Graph} (hScope : ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1) :
    PhaseJoin.AffineClauseVolume.Satisfiable (state g) ↔ Colourable g 3 := by
  constructor
  · rintro ⟨a,parity,binary⟩
    have hasColour (v : Nat) (hv : v ∈ g.1) : ∃ c : Color,a (key v c) = true :=
      parity_has_true (parity _ (List.mem_map_of_mem (List.mem_dedup.mpr hv)))
    classical
    let paint (v : Nat) : Color := if h : v ∈ g.1 then (hasColour v h).choose else 0
    have on (v : Nat) (hv : v ∈ g.1) : a (key v (paint v)) = true := by
      simp only [paint,dite_eq_left hv]
      exact (hasColour v hv).choose_spec
    have different {e : Edge} (he : e ∈ g.2) : paint e.1 ≠ paint e.2 := by
      intro same
      obtain ⟨left,right⟩ := hScope e he
      have onRight : a (key e.2 (paint e.1)) = true := by rw [same]; exact on _ right
      have used : forbid e (paint e.1) ∈ (state g).2 :=
        List.mem_append_right _ (outside_used he (paint e.1))
      have fit := (CNF.eval_eq_true_iff ..).mp binary _ used
      simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,on _ left,onRight] at fit
    refine ⟨paint,fun u _ v _ linked => ?_⟩
    exact ((adjacent_iff ..).mp linked).elim (fun h => different h) (fun h => (different h).symm)
  · rintro ⟨paint,proper⟩
    let a (n : Nat) := n % 3 == (paint (n/3)).val
    have atKey (v : Nat) (c : Color) : a (key v c) = (c == paint v) := by
      have index : (3*v+c.val)/3 = v := by omega
      have color : (3*v+c.val)%3 = c.val := by omega
      unfold a key
      rw [index,color]
      rfl
    have agrees (v : Nat) (c : Color) : a (key v c) = one v (paint v) (key v c) := by
      rw [atKey]
      apply Bool.eq_iff_iff.mpr
      simp [one,key_eq]
    refine ⟨a,?_,?_⟩
    · intro e he
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
      change ([a (key v 0),a (key v 1),a (key v 2)] : List Bool).sum = true
      rw [agrees v 0,agrees v 1,agrees v 2]
      exact one_parity v (paint v)
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro row used
      rcases List.mem_append.mp used with local_ | outer
      · obtain ⟨v,_,hr⟩ := List.mem_flatMap.mp local_
        have all : (mutex (scope v)).eval a = true := by
          refine (CNF.eval_congr (fun n hn => ?_)).trans (one_mutex v (paint v))
          obtain ⟨r,listed,b,lit⟩ := CNF.mem_vars.mp hn
          obtain ⟨⟨x,y⟩,pair,rfl⟩ := List.mem_map.mp listed
          obtain ⟨hx,hy,_⟩ := ordered_mem.mp pair
          have inside : n ∈ scope v := by
            rcases (show (n,b) = (x,false) ∨ (n,b) = (y,false) by simpa [mutexRow] using lit) with eq | eq
            · exact (Prod.mk.inj eq).1.symm ▸ hx
            · exact (Prod.mk.inj eq).1.symm ▸ hy
          obtain ⟨c,rfl⟩ := scope_mem.mp inside
          exact agrees v c
        exact (CNF.eval_eq_true_iff ..).mp all _ hr
      · obtain ⟨e,he,c,rfl⟩ := outside_data outer
        obtain ⟨left,right⟩ := hScope e he
        have different := proper e.1 left e.2 right ((adjacent_iff ..).mpr (Or.inl he))
        by_cases same : c = paint e.1
        · have other : c ≠ paint e.2 := same ▸ different
          simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,atKey,other]
        · simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,atKey,same]

theorem piece_one {g : Graph} (good : Frame g) {v : Nat} (hv : v ∈ g.1) {b : Names}
    (shape : SameNames b v) (a : Nat → Bool) :
    LocalRank.Extends (LocalRank.piece (state g) b) b a ↔
      ∃ c : Color,∀ n ∈ b,a n = one v c n := by
  unfold LocalRank.Extends
  rw [piece_eq hv shape,piece_binary good hv shape]
  constructor
  · rintro ⟨w,system,binary,agrees⟩
    obtain ⟨c,yes⟩ := parity_has_true (system (equation v) List.mem_cons_self)
    refine ⟨c,fun n hn => ?_⟩
    obtain ⟨d,rfl⟩ := scope_mem.mp ((shape n).mp hn)
    rw [← agrees _ hn]
    by_cases eq : d = c
    · subst d
      simp [one,yes]
    · have no : w (key v d) = false := Bool.eq_false_iff.mpr fun h => eq (at_most_one binary h yes)
      simp [one,no,key_eq,eq]
  · rintro ⟨c,agrees⟩
    exact ⟨one v c,fun e he => (List.mem_singleton.mp he).symm ▸ one_parity v c,
      one_mutex v c,fun n hn => (agrees n hn).symm⟩

theorem affine_live (g : Graph) : XORSAT.Satisfiable (state g).1 := by
  let a (n : Nat) : Bool := n % 3 == 0
  refine ⟨a,fun e he => ?_⟩
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
  change ([a (key v 0),a (key v 1),a (key v 2)] : List Bool).sum = true
  have zero : a (key v 0) = true := by simp [a,key]
  have first : a (key v 1) = false := by simp [a,key]
  have second : a (key v 2) = false := by simp [a,key]
  simp [zero,first,second,Bool.zero_eq_false,Bool.add_eq_xor]

theorem observed {g : Graph} (good : Frame g) : ∃ batch,LocalRank.Tables.collect 1 8 (state g) = some batch := by
  apply LocalRank.Tables.collect_complete (w := 3) (thin g) (by decide)
  · intro b hb
    obtain ⟨v,hv,shape⟩ := site_layout hb
    simp [piece_eq hv shape]
  · intro b hb
    obtain ⟨v,hv,shape⟩ := site_layout hb
    rw [boundary_full good hv shape]
    exact same_names_size (region_unique hb) shape

private theorem makes_false {g : Graph} (good : Frame g) (v : Nat) (c : Color) :
    (exterior g).eval (one v c) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨e,he,d,rfl⟩ := outside_data hr
  by_cases first : key e.1 d = key v c
  · have second : key e.2 d ≠ key v c := fun h =>
      good.loopless e he ((key_eq.mp first).1.trans (key_eq.mp h).1.symm)
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,one,second]
  · simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,one,first]

def Data (d : CompatibilityClosure.Domain) (v : Nat) (b : Names) : Prop :=
  SameNames b v ∧ ∀ r, r ∈ d ↔ ∃ c : Color,r = stamp b (one v c)

theorem data_row {d : CompatibilityClosure.Domain} {v : Nat} {b : Names} (h : Data d v b) (c : Color) :
    stamp b (one v c) ∈ d := (h.2 _).mpr ⟨c,rfl⟩

theorem data_owner {d : CompatibilityClosure.Domain} {v w : Nat} {b a : Names}
    (h : Data d v b) (j : Data d w a) : v = w := by
  obtain ⟨c,eq⟩ := (j.2 _).mp (data_row h 0)
  have mem : (key v 0,true) ∈ stamp b (one v 0) := by
    have seen := (h.1 _).mpr (in_scope v 0)
    exact List.mem_map.mpr ⟨_,seen,by simp [one]⟩
  rw [eq] at mem
  obtain ⟨n,hn,eqn⟩ := List.mem_map.mp mem
  have same : n = key v 0 := congrArg Prod.fst eqn
  exact scope_disjoint (in_scope v 0) (same ▸ (j.1 n).mp hn)

private theorem publish_data {g : Graph} (good : Frame g) {b : Names} {v : Nat} (hv : v ∈ g.1)
    (shape : SameNames b v) {t : Report}
    (found : LocalRank.Tables.observeSite 1 8 (state g) (exterior g) (exterior g).distinctVars b = some t) :
    Data t.2.2 v b := by
  have same : boundary (exterior g).distinctVars b = b := by
    rw [← layout_base good,boundary_full good hv shape]
  simp only [LocalRank.Tables.observeSite,same] at found
  have scopeOf := (LocalRank.Tables.observe_data found).1
  have localThin := LocalRank.piece_width (thin g) b
  have thinBase := outside_thin g
  refine ⟨shape,fun r => ?_⟩
  constructor
  · intro positive
    have p := ((LocalRank.Tables.observe_ready found thinBase).2 positive)
    rw [(LocalRank.Tables.observe_ready found thinBase).1] at p
    obtain ⟨a,fit,eq⟩ := (ProjectedPins.projection_exact thinBase _ _).mp p
    change r = stamp t.1 a at eq
    have valid : LocalRank.Extends (LocalRank.piece (state g) b) b a :=
      (LocalRank.Tables.observe_exact found thinBase localThin fit).mp (eq ▸ positive)
    obtain ⟨c,onScope⟩ := (piece_one good hv shape a).mp valid
    refine ⟨c,eq.trans ?_⟩
    rw [scopeOf]
    exact List.map_congr_left fun n hn => congrArg (n,·) (onScope n hn)
  · rintro ⟨c,rfl⟩
    have valid := (piece_one good hv shape (one v c)).mpr ⟨c,by simp⟩
    have accepted := (LocalRank.Tables.observe_exact found thinBase localThin (makes_false good v c)).mpr valid
    simpa only [scopeOf] using accepted

def domains (batch : Batch) : CompatibilityClosure.Domains := batch.2.map fun r => r.2.2

structure Reports (g : Graph) (batch : Batch) : Prop where
  frame : batch.1 = exterior g
  every : ∀ d ∈ domains batch,∃ v ∈ g.1,∃ b : Names,Data d v b
  covers : ∀ v ∈ g.1,∃ d ∈ domains batch,∃ b : Names,Data d v b

theorem collected_reports {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 1 8 (state g) = some batch) : Reports g batch := by
  have narrow := List.all_eq_true.mpr (fun r hr => decide_eq_true (thin g r hr))
  have live := (XORSAT.solve_eq_true_iff _).mpr (affine_live g)
  let out := LocalRank.layout (state g)
  let writes := LocalRank.Tables.gather 1 8 (state g) out
  change (if (state g).2.all AffineBinaryAbsorption.binary then
    if XORSAT.solve (state g).1 then LocalRank.Tables.finish out.2 writes
    else some ([[]],[]) else none) = some batch at hit
  simp only [show (state g).2.all AffineBinaryAbsorption.binary = true from narrow,live,ite_true,
    LocalRank.Tables.finish] at hit
  split at hit
  · rename_i all
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨layout_base good,?_,?_⟩
    · intro d hd
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
      obtain ⟨opt,listed,picked⟩ := List.mem_filterMap.mp ht
      obtain ⟨b,hb,wrote⟩ := List.mem_map.mp listed
      obtain ⟨v,hv,shape⟩ := site_layout hb
      have published := wrote.trans picked
      rw [show out.2 = exterior g from layout_base good] at published
      exact ⟨v,hv,b,publish_data good hv shape published⟩
    · intro v hv
      obtain ⟨b,hb,shape⟩ := site_cover hv
      have listed : LocalRank.Tables.observeSite 1 8 (state g) out.2 out.2.distinctVars b ∈ writes :=
        List.mem_map_of_mem hb
      obtain ⟨t,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ listed)
      have present : t ∈ writes.filterMap id := List.mem_filterMap.mpr ⟨_,listed,wrote⟩
      rw [show out.2 = exterior g from layout_base good] at wrote
      exact ⟨t.2.2,List.mem_map_of_mem present,b,publish_data good hv shape wrote⟩
  · contradiction

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
