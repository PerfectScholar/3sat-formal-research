import ResidualCNFParityEliminationFundamentalCyclesNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8700

def Profile (edges : List Edge) (bits : Labels) : Prop := ∃ p : Potential, Realizes edges bits p

def clip {A : Type} [DecidableEq A] (tag : Edge → A) (block : A) (bits : Labels) : Labels :=
  fun e => if tag e = block then bits e else false

def ClosedUnderClip {A : Type} [DecidableEq A] (edges : List Edge) (tag : Edge → A) : Prop :=
  ∀ bits, Profile edges bits → ∀ block, Profile edges (clip tag block bits)

def Respects {A : Type} (edges tree : List Edge) (tag : Edge → A) : Prop :=
  ∀ e ∈ chords edges tree,∀ t ∈ path tree e,tag t = tag e

theorem profile_iff_chords {edges tree : List Edge} (basis : Spanning edges tree) (bits : Labels) :
    Profile edges bits ↔ ∀ e ∈ chords edges tree, bits e = ((path tree e).map bits).sum := by
  constructor
  · rintro ⟨p,holds⟩ e hd
    have used := (List.mem_filter.mp hd).1
    have value := path_eval basis.forest (forest_nodup basis.forest) (basis.path e used) p
    refine (holds e used).symm.trans (value.trans (congrArg List.sum ?_))
    exact List.map_congr_left (fun d hd => holds d (basis.subset.subset (List.mem_filter.mp hd).1))
  · intro rows
    obtain ⟨p,hp⟩ := forest_realizes basis.forest bits
    refine ⟨p,?_⟩
    intro e he
    by_cases retained : e ∈ tree
    · exact hp e retained
    · have listed : e ∈ chords edges tree := List.mem_filter.mpr ⟨he,by simpa using retained⟩
      exact (path_eval basis.forest (forest_nodup basis.forest) (basis.path e he) p).trans
        ((congrArg List.sum (List.map_congr_left (fun d hd => hp d (List.mem_filter.mp hd).1))).trans
          (rows e listed).symm)

private theorem sum_zeros {A : Type} (xs : List A) : (xs.map (fun _ => false)).sum = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [List.map_cons,List.sum_cons,ih]; rfl

theorem respects_iff_clip {A : Type} [DecidableEq A] {edges tree : List Edge}
    (basis : Spanning edges tree) (tag : Edge → A) :
    Respects edges tree tag ↔ ClosedUnderClip edges tag := by
  constructor
  · intro local_ bits fits c
    have all := (profile_iff_chords basis bits).mp fits
    apply (profile_iff_chords basis (clip tag c bits)).mpr
    intro e he
    by_cases chosen : tag e = c
    · have reads : ((path tree e).map (clip tag c bits)) = (path tree e).map bits := by
        apply List.map_congr_left
        intro d hd
        simp [clip,(local_ e he d hd).trans chosen]
      simp only [clip,chosen,ite_true,reads]
      exact all e he
    · have reads : ((path tree e).map (clip tag c bits)) = (path tree e).map (fun _ => false) := by
        apply List.map_congr_left
        intro d hd
        simp [clip,local_ e he d hd,chosen]
      rw [reads,sum_zeros]
      simp [clip,chosen]
  · intro stable e he t ht
    have trigger := (List.mem_filter.mp ht).2
    have witnessed := (XORSAT.solve_eq_true_iff (experiment tree e t)).mp trigger
    obtain ⟨a,valid⟩ := witnessed
    obtain ⟨differs,units⟩ := (experiment_holds tree e t a).mp valid
    have original : Profile edges (edgeBit a) := ⟨a,fun _ _ => rfl⟩
    obtain ⟨b,clipped⟩ := stable (edgeBit a) original (tag t)
    have repeats : ∀ d ∈ tree, edgeBit b d = edgeBit a d := by
      intro d hd
      have reads := clipped d (basis.subset.subset hd)
      rw [reads]
      by_cases same : d = t
      · subst d
        simp [clip]
      · have zero : edgeBit a d = false := by simpa [unitLabel,same] using units d hd
        simp [clip,zero]
    have same := linked_labels_agree repeats (basis.path e (List.mem_filter.mp he).1)
    by_contra different
    have removed := clipped e (List.mem_filter.mp he).1
    have no : tag e ≠ tag t := Ne.symm different
    rw [same,differs] at removed
    simp [clip,no] at removed

def Step (edges tree : List Edge) (e d : Edge) : Prop := e ∈ chords edges tree ∧ d ∈ path tree e

def SameBlock (edges tree : List Edge) (e d : Edge) : Prop := Relation.EqvGen (Step edges tree) e d

theorem tag_constant_of_sameBlock {A : Type} {edges tree : List Edge} {tag : Edge → A}
    (proper : Respects edges tree tag) {e d : Edge} (h : SameBlock edges tree e d) : tag e = tag d := by
  induction h with
  | rel x y one => exact (proper x one.1 y one.2).symm
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ first last => exact first.trans last

theorem marker_respects (edges tree : List Edge) (root : Edge) :
    Respects edges tree (fun e => @decide (SameBlock edges tree root e) (Classical.propDecidable _)) := by
  classical
  intro e he d hd
  have joined : SameBlock edges tree e d := Relation.EqvGen.rel e d ⟨he,hd⟩
  have same : SameBlock edges tree root d ↔ SameBlock edges tree root e :=
    ⟨fun p => Relation.EqvGen.trans _ _ _ p (Relation.EqvGen.symm _ _ joined),
      fun p => Relation.EqvGen.trans _ _ _ p joined⟩
  exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (propext same)

theorem sameBlock_of_clip {edges tree : List Edge} (basis : Spanning edges tree) {e d : Edge} :
    SameBlock edges tree e d ↔
      ∀ tag : Edge → Bool, ClosedUnderClip edges tag → tag e = tag d := by
  classical
  constructor
  · intro same tag cuts
    exact tag_constant_of_sameBlock ((respects_iff_clip basis tag).mpr cuts) same
  · intro all
    let tag (v : Edge) : Bool := @decide (SameBlock edges tree e v) (Classical.propDecidable _)
    have cuts := (respects_iff_clip basis tag).mp (marker_respects edges tree e)
    have same := all tag cuts
    have reflex : tag e = true := decide_eq_true (Relation.EqvGen.refl e)
    exact of_decide_eq_true (same.symm.trans reflex)

theorem spanning_blocks_invariant {edges first last : List Edge}
    (one : Spanning edges first) (two : Spanning edges last) (e d : Edge) :
    SameBlock edges first e d ↔ SameBlock edges last e d :=
  (sameBlock_of_clip one).trans (sameBlock_of_clip two).symm

theorem blocks_of_same_edges {edges other first last : List Edge}
    (membership : ∀ e : Edge,e ∈ edges ↔ e ∈ other)
    (one : Spanning edges first) (two : Spanning other last) (e d : Edge) :
    SameBlock edges first e d ↔ SameBlock other last e d := by
  have profiles (bits : Labels) : Profile edges bits ↔ Profile other bits :=
    ⟨fun ⟨p,model⟩ => ⟨p,fun u hu => model u ((membership u).mpr hu)⟩,
     fun ⟨p,model⟩ => ⟨p,fun u hu => model u ((membership u).mp hu)⟩⟩
  have clips (tag : Edge → Bool) : ClosedUnderClip edges tag ↔ ClosedUnderClip other tag :=
    ⟨fun cuts bits model block => (profiles _).mp (cuts _ ((profiles _).mpr model) block),
     fun cuts bits model block => (profiles _).mpr (cuts _ ((profiles _).mp model) block)⟩
  rw [sameBlock_of_clip one,sameBlock_of_clip two]
  exact ⟨fun all tag cut => all tag ((clips tag).mpr cut),
    fun all tag cut => all tag ((clips tag).mp cut)⟩

private theorem links_of_contained_path {tree region : List Edge} (forest : Forest tree)
    {e : Edge} (joined : Linked tree e.1 e.2) (inside : path tree e ⊆ region) :
    Linked region e.1 e.2 := by
  classical
  by_contra missing
  let probe (v : Nat) : Bool := decide (Linked region e.1 v)
  have ends : edgeBit probe e = true := by
    have yes : Linked region e.1 e.1 := Relation.EqvGen.refl _
    simp [edgeBit,probe,yes,missing]
  have all (d : Edge) (hd : d ∈ path tree e) : edgeBit probe d = false := by
    have local_ : Linked region d.1 d.2 := Relation.EqvGen.rel _ _ (inside hd)
    have same : Linked region e.1 d.1 ↔ Linked region e.1 d.2 :=
      ⟨fun p => Relation.EqvGen.trans _ _ _ p local_,
        fun p => Relation.EqvGen.trans _ _ _ p (Relation.EqvGen.symm _ _ local_)⟩
    simp [edgeBit,probe,same]
  have zero := congrArg List.sum (List.map_congr_left all)
  rw [sum_zeros] at zero
  rw [path_eval forest (forest_nodup forest) joined probe,zero] at ends
  contradiction

def slice {A : Type} [DecidableEq A] (tag : Edge → A) (block : A) (edges : List Edge) : List Edge :=
  edges.filter fun e => decide (tag e = block)

theorem slice_spans {A : Type} [DecidableEq A] {edges tree : List Edge}
    (basis : Spanning edges tree) {tag : Edge → A} (cuts : ClosedUnderClip edges tag) (block : A) :
    Spanning (slice tag block edges) (slice tag block tree) := by
  have good := (respects_iff_clip basis tag).mpr cuts
  have every : (slice tag block tree) ⊆ tree := fun _ h => (List.mem_filter.mp h).1
  have free : FreeLabels (slice tag block tree) := by
    intro bits
    obtain ⟨a,realizes⟩ := forest_realizes basis.forest bits
    exact ⟨a,fun e used => realizes e (every used)⟩
  refine ⟨basis.subset.filter _,freeLabels_forest ((forest_nodup basis.forest).filter _) free,?_⟩
  intro e he
  obtain ⟨present,chosen⟩ := List.mem_filter.mp he
  by_cases already : e ∈ tree
  · exact Relation.EqvGen.rel _ _ (List.mem_filter.mpr ⟨already,chosen⟩)
  · have eligible : e ∈ chords edges tree := List.mem_filter.mpr ⟨present,by simpa using already⟩
    apply links_of_contained_path basis.forest (basis.path e present)
    intro d used
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp used).1,
      decide_eq_true ((good e eligible d used).trans (of_decide_eq_true chosen))⟩

theorem block_tree_count {A : Type} [DecidableEq A] {edges first last : List Edge}
    (one : Spanning edges first) (two : Spanning edges last)
    {tag : Edge → A} (cuts : ClosedUnderClip edges tag) (block : A) :
    (slice tag block first).length = (slice tag block last).length := by
  have a := profile_count (slice_spans one cuts block)
  have b := profile_count (slice_spans two cuts block)
  exact Nat.pow_right_injective (by decide : 1 < (2 : Nat)) (a.symm.trans b)


def decodeKey (v : Nat) : Edge := (v/2).unpair

def readProfile (bits : Labels) (v : Nat) : Bool := bits (decodeKey v)

theorem decode_key (e : Edge) : decodeKey (key e) = e := by
  have half : key e / 2 = edgeId e := by unfold key port; omega
  simp [decodeKey,half,edgeId]

def ExactOnProfiles (edges : List Edge) (board : Equations) : Prop :=
  ∀ bits, board.Holds (readProfile bits) ↔ Profile edges bits

def RowsRespect {A : Type} (tag : Edge → A) (board : Equations) : Prop :=
  ∀ r ∈ board,∀ x ∈ r.vars,∀ y ∈ r.vars,tag (decodeKey x) = tag (decodeKey y)

theorem affine_implies_clip {A : Type} [DecidableEq A] {edges : List Edge} {board : Equations}
    (exact_ : ExactOnProfiles edges board) {tag : Edge → A} (localRows : RowsRespect tag board) :
    ClosedUnderClip edges tag := by
  intro bits model block
  have fit := (exact_ bits).mpr model
  have base := (exact_ (fun _ => false)).mpr ⟨fun _ => false,fun _ _ => rfl⟩
  apply (exact_ _).mp
  intro r hr
  by_cases empty : r.vars = []
  · have zero := base r hr
    simpa only [AffineEquation.Holds,empty,List.map_nil] using zero
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil r.vars empty
    by_cases chosen : tag (decodeKey v) = block
    · have same : r.vars.map (readProfile (clip tag block bits)) = r.vars.map (readProfile bits) :=
        List.map_congr_left (fun y hy => by
          simp [readProfile,clip,(localRows r hr y hy v hv).trans chosen])
      have result := fit r hr
      simpa only [AffineEquation.Holds,same] using result
    · have same : r.vars.map (readProfile (clip tag block bits)) =
          r.vars.map (readProfile (fun _ => false)) :=
        List.map_congr_left (fun y hy => by simp [readProfile,clip,localRows r hr y hy v hv,chosen])
      have result := base r hr
      simpa only [AffineEquation.Holds,same] using result

theorem affine_cannot_split_block {A : Type} [DecidableEq A] {edges tree : List Edge}
    (basis : Spanning edges tree) {board : Equations} (exact_ : ExactOnProfiles edges board)
    {tag : Edge → A} (localRows : RowsRespect tag board)
    {e d : Edge} (same : SameBlock edges tree e d) : tag e = tag d :=
  tag_constant_of_sameBlock ((respects_iff_clip basis tag).mpr (affine_implies_clip exact_ localRows)) same

private theorem triangle_even (p : Potential) (u v w : Nat) :
    edgeBit p (u,w) = (edgeBit p (u,v) ^^ edgeBit p (v,w)) := by
  change (p u ^^ p w) = ((p u ^^ p v) ^^ (p v ^^ p w))
  cases p u <;> cases p v <;> cases p w <;> rfl

theorem triangle_tags {A : Type} [DecidableEq A] {edges : List Edge} {tag : Edge → A}
    (separates : ClosedUnderClip edges tag) {u v w : Nat}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (a : (u,v) ∈ edges) (b : (u,w) ∈ edges) (c : (v,w) ∈ edges) :
    tag (u,v) = tag (u,w) ∧ tag (u,v) = tag (v,w) := by
  constructor
  · by_contra split
    let p (x : Nat) : Bool := x == u
    have first : edgeBit p (u,v) = true := by simp [p,edgeBit,Ne.symm uv]
    have last : edgeBit p (v,w) = false := by simp [p,edgeBit,Ne.symm uv,Ne.symm uw]
    obtain ⟨q,on⟩ := separates (edgeBit p) ⟨p,fun _ _ => rfl⟩ (tag (u,v))
    have one := on (u,v) a
    have two := on (u,w) b
    have three := on (v,w) c
    simp only [clip,ite_eq_right (Ne.symm split),first,last,ite_self] at one two three
    have parity := triangle_even q u v w
    rw [one,two,three] at parity
    contradiction
  · by_contra split
    let p (x : Nat) : Bool := x == v
    have first : edgeBit p (u,v) = true := by simp [p,edgeBit,uv]
    have other : edgeBit p (u,w) = false := by simp [p,edgeBit,uv,Ne.symm vw]
    obtain ⟨q,on⟩ := separates (edgeBit p) ⟨p,fun _ _ => rfl⟩ (tag (u,v))
    have one := on (u,v) a
    have two := on (u,w) b
    have three := on (v,w) c
    simp only [clip,ite_eq_right (Ne.symm split),first,other,ite_self] at one two three
    have parity := triangle_even q u v w
    rw [one,two,three] at parity
    contradiction

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks
