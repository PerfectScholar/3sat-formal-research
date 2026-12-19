import ResidualWideRelativeColourCNFCompile

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CNFInput

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_agree region_unique region_cover boundary boundary_mem)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PhaseJoin.Cofactor
open ScopeAffineSamples (visible coefficient positions block equationAt)

set_option maxHeartbeats 750000

theorem table_choices {g : Graph} (good : Frame g) {t : ScopeTable} (ht : t ∈ tables g) :
    ∃ v ∈ g.1, SameNames t.1 v ∧ ∀ w, w ∈ t.2 ↔ ∃ c : Color,w = t.1.map (one v c) := by
  obtain ⟨reg,packet⟩ := table_region good ht
  obtain ⟨v,hv,names,_,words⟩ := packet_rows good reg packet
  exact ⟨v,hv,names,words⟩

theorem table_covers {g : Graph} (good : Frame g) {v : Nat} (hv : v ∈ g.1) :
    ∃ t ∈ tables g, SameNames t.1 v := by
  obtain ⟨b,hb,names⟩ := region_for hv
  have used : b ∈ (tables g).map Prod.fst := (table_scopes good).symm ▸ hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
  exact ⟨t,ht,names⟩

private theorem uses_block {g : Graph} {t : ScopeTable} {i : Nat} {e : AffineEquation Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) (he : e ∈ block t i) : e ∈ (compiled g).1 :=
  List.mem_flatMap.mpr ⟨(t,i),ht,he⟩

private theorem position_of {t : ScopeTable} {w : List Bool} {k : Nat} (listed : t.2[k]? = some w)
    {test : List Bool → Bool} (yes : test w = true) : k ∈ positions t test :=
  List.mem_map.mpr ⟨(w,k),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr listed,yes⟩,rfl⟩

private theorem touches_at {b : Names} {e : AffineEquation Nat} {n : Nat}
    (inRow : n ∈ e.vars) (inSite : n ∈ b) : LocalRank.touches b e = true :=
  List.any_eq_true.mpr ⟨n,inRow,List.contains_iff_mem.mpr inSite⟩

private theorem site_nonempty {s : LocalRank.Mixed} {b : Names} (hb : b ∈ (LocalRank.layout s).1) :
    ∃ n,n ∈ b := by
  change b ∈ regions (LocalRank.incidence s.1) at hb
  obtain ⟨n,active,rfl⟩ := Blocks.block_cases (TwoTerminal.SignedIncidence.Components.discover_mem.mp hb)
  exact ⟨n,(Blocks.offer_mem active).mpr (Blocks.reach_active active _).1⟩

attribute [local irreducible] compiled tables in
theorem region_for_table {g : Graph} (good : Frame g) {t : ScopeTable} {i : Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) :
    ∃ b ∈ (LocalRank.layout (compiled g)).1, ∀ n,n ∈ b ↔ n ∈ support t i := by
  obtain ⟨v,_,shape,words⟩ := table_choices good (List.fst_mem_of_mem_zipIdx ht)
  let parity : AffineEquation Nat := ⟨(positions t (fun _ => true)).map (coefficient i),true⟩
  have used : parity ∈ (compiled g).1 := uses_block ht List.mem_cons_self
  obtain ⟨k,wrote⟩ := List.mem_iff_getElem?.mp ((words (t.1.map (one v 0))).mpr ⟨0,rfl⟩)
  have keyIn : coefficient i k ∈ parity.vars := List.mem_map_of_mem (position_of wrote rfl)
  have inF : LocalRank.incidenceRow parity ∈ LocalRank.incidence (compiled g).1 :=
    List.mem_map_of_mem used
  have label : (coefficient i k,true) ∈ LocalRank.incidenceRow parity := List.mem_map_of_mem keyIn
  have present : coefficient i k ∈ (LocalRank.incidence (compiled g).1).vars :=
    CNF.mem_vars.mpr ⟨_,inF,true,label⟩
  obtain ⟨b,hb,inB⟩ := region_cover present
  have owns : b ⊆ support t i := by
    obtain ⟨u,j,hu,inSupport⟩ := compiled_site good hb
    have jEq := support_apart good ht hu (List.mem_append_right _ keyIn) (inSupport inB)
    subst j
    exact entry_unique hu ht ▸ inSupport
  have selectors : parity.vars ⊆ b := LocalRank.affine_region_closed hb used (touches_at keyIn inB)
  refine ⟨b,hb,fun n => ⟨fun h => owns h,?_⟩⟩
  intro h
  rcases List.mem_append.mp h with bit | coeff
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp bit
    obtain ⟨c,rfl⟩ := scope_mem.mp ((shape x).mp hx)
    let read := equationAt t i (key v c)
    have wroteRead : read ∈ (compiled g).1 := uses_block ht
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
    obtain ⟨j,exactWord⟩ := List.mem_iff_getElem?.mp ((words (t.1.map (one v c))).mpr ⟨c,rfl⟩)
    have yes : SameScopeTrim.value t.1 (t.1.map (one v c)) (key v c) = true := by
      rw [stamp_value hx]
      simp [one]
    have token : coefficient i j ∈ read.vars := List.mem_cons_of_mem _
      (List.mem_map_of_mem (position_of exactWord yes))
    have linked := touches_at token (selectors (List.mem_map_of_mem (position_of exactWord rfl)))
    exact LocalRank.affine_region_closed hb wroteRead linked List.mem_cons_self
  · exact selectors coeff

attribute [local irreducible] compiled tables in
theorem region_to_table {g : Graph} (good : Frame g) {b : Names}
    (hb : b ∈ (LocalRank.layout (compiled g)).1) :
    ∃ t i,(t,i) ∈ (tables g).zipIdx ∧ ∀ n,n ∈ b ↔ n ∈ support t i := by
  obtain ⟨t,i,ht,owns⟩ := compiled_site good hb
  obtain ⟨a,ha,names⟩ := region_for_table good ht
  obtain ⟨n,hn⟩ := site_nonempty hb
  have same := region_agree (f := LocalRank.incidence (compiled g).1) hb ha hn ((names n).mpr (owns hn))
  exact ⟨t,i,ht,same.symm ▸ names⟩

theorem visible_in_support {t : ScopeTable} {i n : Nat} :
    visible n ∈ support t i ↔ n ∈ t.1 := by
  refine ⟨fun h => ?_,fun h => List.mem_append_left _ (List.mem_map_of_mem h)⟩
  rcases List.mem_append.mp h with yes | no
  · obtain ⟨m,hm,same⟩ := List.mem_map.mp yes
    exact visible_eq same ▸ hm
  · obtain ⟨k,_,eq⟩ := List.mem_map.mp no
    exact (visible_ne_coefficient n i k eq.symm).elim

private theorem inside_on {b a : Names} {r : Clause Nat}
    (same : ∀ n, visible n ∈ b ↔ n ∈ a) :
    LocalRank.inside b (r.relabel visible) = LocalRank.inside a r := by
  unfold LocalRank.inside Clause.relabel
  rw [List.isEmpty_map,List.all_map]
  refine congrArg (fun yes => !r.isEmpty && yes) (List.all_congr rfl fun l => ?_)
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans ((same l.1).trans List.contains_iff_mem.symm))

attribute [local irreducible] compiled tables state in
theorem compiled_layout {g : Graph} (good : Frame g) :
    (LocalRank.layout (compiled g)).2 = (exterior g).relabel visible := by
  have tests (r : Clause Nat) :
      ((LocalRank.layout (compiled g)).1.any fun b => LocalRank.inside b (r.relabel visible)) =
        ((LocalRank.layout (state g)).1.any fun a => LocalRank.inside a r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨b,hb,yes⟩
      obtain ⟨t,i,ht,names⟩ := region_to_table good hb
      obtain ⟨v,hv,site,_⟩ := table_choices good (List.fst_mem_of_mem_zipIdx ht)
      obtain ⟨a,ha,shape⟩ := site_cover hv
      have same : ∀ n, visible n ∈ b ↔ n ∈ a :=
        fun n => (names _).trans (visible_in_support.trans ((site n).trans (shape n).symm))
      exact ⟨a,ha,(inside_on (r := r) same).symm.trans yes⟩
    · rintro ⟨a,ha,yes⟩
      obtain ⟨v,hv,shape⟩ := site_layout ha
      obtain ⟨t,ht,site⟩ := table_covers good hv
      obtain ⟨i,wrote⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨b,hb,names⟩ := region_for_table good (List.mk_mem_zipIdx_iff_getElem?.mpr wrote)
      have same : ∀ n, visible n ∈ b ↔ n ∈ a :=
        fun n => (names _).trans (visible_in_support.trans ((site n).trans (shape n).symm))
      exact ⟨b,hb,(inside_on (r := r) same).trans yes⟩
  have rawBinary : (compiled g).2 = (binaryPart g).relabel visible := by unfold compiled; rfl
  have mixedBinary : (state g).2 = localPart g ++ exterior g := by unfold state; rfl
  have rawCross : (LocalRank.layout (compiled g)).2 =
      LocalRank.cross (LocalRank.layout (compiled g)).1 ((binaryPart g).relabel visible) := by
    change LocalRank.cross (LocalRank.layout (compiled g)).1 (compiled g).2 = _
    rw [rawBinary]
  have mixedCross : (LocalRank.layout (state g)).2 =
      LocalRank.cross (LocalRank.layout (state g)).1 (localPart g ++ exterior g) := by
    change LocalRank.cross (LocalRank.layout (state g)).1 (state g).2 = _
    rw [mixedBinary]
  rw [rawCross,← layout_base good,mixedCross]
  change (((localPart g ++ exterior g).map (Clause.relabel visible)).filter
      (fun r => !((LocalRank.layout (compiled g)).1.any (fun b => LocalRank.inside b r)))) =
    (((localPart g ++ exterior g).filter
      (fun r => !((LocalRank.layout (state g)).1.any (fun b => LocalRank.inside b r)))).map (Clause.relabel visible))
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r _
  exact congrArg (! ·) (tests r)

theorem compiled_piece_binary {g : Graph} (good : Frame g) {b : Names} {t : ScopeTable} {i v : Nat}
    (hv : v ∈ g.1) (shape : SameNames t.1 v) (names : ∀ n,n ∈ b ↔ n ∈ support t i) :
    (LocalRank.piece (compiled g) b).2 = (RelativePositiveBoundary.Barrier.ReadyImage.mutex (scope v)).relabel visible := by
  obtain ⟨a,_,original⟩ := site_cover hv
  rw [← piece_binary good hv original]
  change (((localPart g ++ exterior g).map (Clause.relabel visible)).filter (LocalRank.inside b)) =
    (((localPart g ++ exterior g).filter (LocalRank.inside a)).map (Clause.relabel visible))
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r _
  exact inside_on fun n => (names _).trans (visible_in_support.trans ((shape n).trans (original n).symm))

theorem compiled_piece_affine {g : Graph} (good : Frame g) {b : Names} {t : ScopeTable} {i : Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) (names : ∀ n,n ∈ b ↔ n ∈ support t i) :
    (LocalRank.piece (compiled g) b).1 = block t i := by
  rw [compiled_piece_filter good ht (fun _ h => (names _).mp h)]
  apply List.filter_eq_self.mpr
  intro e he
  have nonempty : e.vars ≠ [] := by
    rcases List.mem_cons.mp he with rfl | rest
    · obtain ⟨v,_,_,words⟩ := table_choices good (List.fst_mem_of_mem_zipIdx ht)
      obtain ⟨k,wrote⟩ := (List.mem_iff_getElem?.mp ((words (t.1.map (one v 0))).mpr ⟨0,rfl⟩))
      exact List.ne_nil_of_mem (List.mem_map_of_mem (f := coefficient i) (position_of wrote rfl))
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp rest
      exact List.cons_ne_nil _ _
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact touches_at hx ((names _).mpr (vars_in_support he hx))

theorem compiled_ports {g : Graph} (good : Frame g) {b : Names} {t : ScopeTable} {i v : Nat}
    (hv : v ∈ g.1) (shape : SameNames t.1 v) (names : ∀ n,n ∈ b ↔ n ∈ support t i) :
    ∀ n, n ∈ boundary (LocalRank.layout (compiled g)).2.distinctVars b ↔ n ∈ t.1.map visible := by
  intro n
  rw [boundary_mem,compiled_layout good]
  constructor
  · rintro ⟨inside,global⟩
    have used := CNF.mem_distinctVars.mp global
    rw [CNF.vars_relabel] at used
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp used
    exact List.mem_map_of_mem (visible_in_support.mp ((names _).mp inside))
  · intro h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨c,rfl⟩ := scope_mem.mp ((shape m).mp hm)
    refine ⟨(names _).mpr (visible_in_support.mpr hm),CNF.mem_distinctVars.mpr ?_⟩
    rw [CNF.vars_relabel]
    exact List.mem_map_of_mem (CNF.mem_distinctVars.mp (keys_in_exterior good hv c))

private theorem one_parity (v : Nat) (c : Color) : (equation v).Holds (one v c) := by
  change ([one v c (key v 0),one v c (key v 1),one v c (key v 2)] : List Bool).sum = true
  have same (d : Color) : one v c (key v d) = (d == c) := by
    apply Bool.eq_iff_iff.mpr
    simp [one,key_eq]
  simp only [same]
  fin_cases c <;> rfl

private theorem parity_congr {v : Nat} {a b : Nat → Bool} (same : ∀ n ∈ scope v,a n = b n) :
    (equation v).Holds a ↔ (equation v).Holds b := by
  unfold equation AffineEquation.Holds
  rw [List.map_congr_left same]

private theorem parity_triple {v : Nat} {a b c : Nat → Bool} (ha : (equation v).Holds a)
    (hb : (equation v).Holds b) (hc : (equation v).Holds c) :
    (equation v).Holds (ScopeAffineSamples.xorTriple a b c) := by
  have law := (isPolymorphism_parity_iff.mp (equation v).isPolymorphism_parity) a ha b hb c hc
  have eq : ScopeAffineSamples.xorTriple a b c = a + b + c := by
    funext n
    simp [ScopeAffineSamples.xorTriple,Bool.add_eq_xor]
  exact eq.symm ▸ law

private theorem choice_bits (v : Nat) {a : Nat → Bool} (odd : (equation v).Holds a) :
    (∃ c : Color,∀ n ∈ scope v,a n = one v c n) ∨ (∀ n ∈ scope v,a n = true) := by
  have on (d c : Color) : one v c (key v d) = (d == c) := by
    apply Bool.eq_iff_iff.mpr
    simp [one,key_eq]
  change ([a (key v 0),a (key v 1),a (key v 2)] : List Bool).sum = true at odd
  have casesBits : (∃ c : Color,∀ d : Color,a (key v d) = (d == c)) ∨ (∀ d : Color,a (key v d) = true) := by
    cases h0 : a (key v 0) <;> cases h1 : a (key v 1) <;> cases h2 : a (key v 2) <;>
      simp [h0,h1,h2,Bool.zero_eq_false,Bool.add_eq_xor] at odd <;>
      first
      | solve | left; refine ⟨0,?_⟩; intro d; fin_cases d <;> simp [h0,h1,h2]
      | solve | left; refine ⟨1,?_⟩; intro d; fin_cases d <;> simp [h0,h1,h2]
      | solve | left; refine ⟨2,?_⟩; intro d; fin_cases d <;> simp [h0,h1,h2]
      | right; intro d; fin_cases d <;> simp [h0,h1,h2]
  rcases casesBits with ⟨c,bits⟩ | all
  · exact Or.inl ⟨c,fun n hn => by obtain ⟨d,rfl⟩ := scope_mem.mp hn; rw [on,bits]⟩
  · exact Or.inr (fun n hn => by obtain ⟨d,rfl⟩ := scope_mem.mp hn; exact all d)

theorem choices_affine {t : ScopeTable} {v : Nat} (shape : SameNames t.1 v)
    (words : ∀ w,w ∈ t.2 ↔ ∃ c : Color,w = t.1.map (one v c)) (a : Nat → Bool) :
    ScopeAffineSamples.AffineReads t a ↔ (equation v).Holds a := by
  have reads (c : Color) : ScopeAffineSamples.AffineReads t (one v c) :=
    (ScopeAffineSamples.affineReads_congr fun _ hn => stamp_value hn).mp
      (ScopeAffineSamples.row_affine ((words (t.1.map (one v c))).mpr ⟨c,rfl⟩))
  constructor
  · intro fit
    refine ScopeAffineSamples.affine_induction fit (good := (equation v).Holds)
      (fun _ _ _ => parity_triple) (fun b same => (parity_congr (fun n hn => same n ((shape n).mpr hn))).mp) ?_
    intro w hw
    obtain ⟨c,rfl⟩ := (words w).mp hw
    exact (parity_congr (a := SameScopeTrim.value t.1 (t.1.map (one v c)))
      (fun n hn => stamp_value ((shape n).mpr hn))).mpr (one_parity v c)
  · intro fit
    rcases choice_bits v fit with ⟨c,same⟩ | all
    · exact (ScopeAffineSamples.affineReads_congr (fun n hn => same n ((shape n).mp hn))).mpr (reads c)
    · refine (ScopeAffineSamples.affineReads_congr (b := ScopeAffineSamples.xorTriple
        (one v 0) (one v 1) (one v 2)) (fun n hn => ?_)).mpr
        (ScopeAffineSamples.affineReads_triple t _ _ _ (reads 0) (reads 1) (reads 2))
      rw [all n ((shape n).mp hn)]
      obtain ⟨c,rfl⟩ := scope_mem.mp ((shape n).mp hn)
      have bit (c d : Color) : one v d (key v c) = (c == d) := by
        apply Bool.eq_iff_iff.mpr
        simp [one,key_eq]
      simp only [ScopeAffineSamples.xorTriple,bit]
      fin_cases c <;> rfl

theorem block_projection (t : ScopeTable) (i : Nat) (a : Nat → Bool) :
    (∃ w,(block t i).Holds w ∧ ∀ n,w (visible n) = a n) ↔ ScopeAffineSamples.AffineReads t a := by
  constructor
  · rintro ⟨w,holds,agrees⟩
    obtain ⟨odd,bits⟩ := (ScopeAffineSamples.block_exact t i w).mp holds
    exact ⟨w ∘ coefficient i,odd,fun n hn => (bits n hn).trans (agrees n)⟩
  · rintro ⟨coeff,odd,bits⟩
    let w (n : Nat) := if n % 2 = 0 then a (n / 2) else coeff (Nat.unpair (n / 2)).2
    have orig (n : Nat) : w (visible n) = a n := by
      simp [w,visible,show (2*n) % 2 = 0 by omega,show (2*n) / 2 = n by omega]
    have atCoeff (j : Nat) : w (coefficient i j) = coeff j := by
      have quo : (2*Nat.pair i j+1)/2 = Nat.pair i j := by omega
      simp [w,coefficient,quo,Nat.unpair_pair]
    have same : w ∘ coefficient i = coeff := funext atCoeff
    exact ⟨w,(ScopeAffineSamples.block_exact t i w).mpr
      ⟨by rw [same]; exact odd,fun n hn => by rw [orig,same]; exact bits n hn⟩,orig⟩

theorem compiled_piece_choices {g : Graph} (good : Frame g) {b : Names} {t : ScopeTable} {i v : Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) (hv : v ∈ g.1) (shape : SameNames t.1 v)
    (words : ∀ w,w ∈ t.2 ↔ ∃ c : Color,w = t.1.map (one v c))
    (names : ∀ n,n ∈ b ↔ n ∈ support t i) (a : Nat → Bool) :
    LocalRank.Extends (LocalRank.piece (compiled g) b) (boundary (LocalRank.layout (compiled g)).2.distinctVars b) a ↔
      ∃ c : Color,∀ n ∈ t.1,a (visible n) = one v c n := by
  have ports := compiled_ports good hv shape names
  unfold LocalRank.Extends
  rw [compiled_piece_affine good ht names,compiled_piece_binary good hv shape names]
  constructor
  · rintro ⟨w,holds,fit,agrees⟩
    have read := (block_projection t i (w ∘ visible)).mp ⟨w,holds,fun _ => rfl⟩
    have parity := (choices_affine shape words _).mp read
    have original : LocalRank.Extends (LocalRank.piece (state g) t.1) t.1 (w ∘ visible) := by
      unfold LocalRank.Extends
      rw [piece_eq hv shape,piece_binary good hv shape]
      exact ⟨w ∘ visible,fun e he => (List.mem_singleton.mp he).symm ▸ parity,
        by simpa only [CNF.eval_relabel] using fit,fun _ _ => rfl⟩
    obtain ⟨c,same⟩ := (piece_one good hv shape _).mp original
    exact ⟨c,fun n hn => (agrees _ ((ports _).mpr (List.mem_map_of_mem hn))).symm.trans (same n hn)⟩
  · rintro ⟨c,same⟩
    have read := (choices_affine shape words (one v c)).mpr (one_parity v c)
    obtain ⟨w,holds,orig⟩ := (block_projection t i _).mpr read
    have fit := (CNF.eval_eq_true_iff ..).mp (single_binary good v c)
    refine ⟨w,holds,?_,?_⟩
    · rw [CNF.eval_relabel,show w ∘ visible = one v c from funext orig]
      exact (CNF.eval_eq_true_iff ..).mpr fun r hr => fit r
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,hr⟩))
    · intro n hn
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((ports _).mp hn)
      exact (orig x).trans (same x hx).symm

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CNFInput
