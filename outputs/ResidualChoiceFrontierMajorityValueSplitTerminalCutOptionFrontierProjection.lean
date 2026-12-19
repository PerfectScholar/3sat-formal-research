import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionPreparation
import ResidualChoiceFrontierMajorityValueSplitTerminalCutNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier

open Merge (Edges Arc Walk connected connected_exact)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def Within (live : List Nat) (extra : Edges) : Prop :=
  ∀ e ∈ extra, e.1 ∈ live ∧ e.2 ∈ live

def Agrees (live : List Nat) (a b : Edges) : Prop :=
  ∀ x ∈ live, ∀ y ∈ live, Walk a x y ↔ Walk b x y

theorem agrees_smaller {live next : List Nat} {a b : Edges} (same : Agrees live a b)
    (sub : next ⊆ live) : Agrees next a b :=
  fun x hx y hy => same x (sub hx) y (sub hy)

private theorem split_arc {a b : Edges} {x y : Nat} (step : Arc (a++b) x y) :
    Arc a x y ∨ Arc b x y := by
  rcases step with direct | back
  · exact (List.mem_append.mp direct).imp Or.inl Or.inl
  · exact (List.mem_append.mp back).imp Or.inr Or.inr

private theorem append_transfer {live : List Nat} {a b extra : Edges} {s t : Nat}
    (supports : Within live extra) (sIn : s ∈ live) (tIn : t ∈ live)
    (transfer : ∀ x ∈ live, ∀ y ∈ live, Walk a x y → Walk b x y)
    (walk : Walk (a++extra) s t) : Walk (b++extra) s t := by
  have extension {z : Nat} (path : Walk (a++extra) s z) :
      ∃ origin ∈ live, Walk (b++extra) s origin ∧ Walk a origin z := by
    induction path with
    | refl => exact ⟨s,sIn,.refl,.refl⟩
    | @tail x y _ hop ih =>
      obtain ⟨u,uIn,before,tail⟩ := ih
      rcases split_arc hop with earlier | later
      · exact ⟨u,uIn,before,tail.tail earlier⟩
      · have xy : x ∈ live ∧ y ∈ live :=
          later.elim (fun h => supports _ h) (fun h => (supports _ h).symm)
        have converted := walk_mono (fun _ h => List.mem_append_left extra h) (transfer u uIn x xy.1 tail)
        have last : Arc (b++extra) x y :=
          later.imp (List.mem_append_right b) (List.mem_append_right b)
        exact ⟨y,xy.2,(before.trans converted).tail last,.refl⟩
  obtain ⟨z,zIn,early,late⟩ := extension walk
  exact early.trans (walk_mono (fun _ h => List.mem_append_left _ h) (transfer z zIn t tIn late))

theorem append_agrees {live : List Nat} {a b extra : Edges}
    (same : Agrees live a b) (supports : Within live extra) :
    Agrees live (a++extra) (b++extra) := by
  intro x hx y hy
  exact ⟨append_transfer supports hx hy (fun p hp q hq => (same p hp q hq).mp),
    append_transfer supports hx hy (fun p hp q hq => (same p hp q hq).mpr)⟩

def pairs (live : List Nat) : Edges :=
  live.flatMap fun x => live.map ((x,·))

private theorem mem_pairs {live : List Nat} {x y : Nat} : (x,y) ∈ pairs live ↔ x ∈ live ∧ y ∈ live := by
  simp [pairs,List.mem_flatMap,List.mem_map]

def project (live : List Nat) (g : Edges) : Edges :=
  (pairs live).filter fun e => Decidable.decide (e.1 < e.2) && connected g e.1 e.2

theorem project_edge {live : List Nat} {g : Edges} {x y : Nat} :
    (x,y) ∈ project live g ↔ (x ∈ live ∧ y ∈ live) ∧ x < y ∧ Walk g x y := by
  simp only [project,List.mem_filter,mem_pairs,Bool.and_eq_true,decide_eq_true_eq,connected_exact]

theorem project_exact (live : List Nat) (g : Edges) : Agrees live (project live g) g := by
  have lift {x y : Nat} (path : Walk (project live g) x y) : Walk g x y := by
    induction path with
    | refl => exact .refl
    | tail _ hop ih =>
      have one := hop.elim (fun h => (project_edge.mp h).2.2) (fun h => walk_reverse (project_edge.mp h).2.2)
      exact ih.trans one
  intro x hx y hy
  refine ⟨lift,fun path => ?_⟩
  rcases Nat.lt_trichotomy x y with xy | rfl | yx
  · exact Relation.ReflTransGen.single (.inl (project_edge.mpr ⟨⟨hx,hy⟩,xy,path⟩))
  · exact .refl
  · exact Relation.ReflTransGen.single (.inr (project_edge.mpr ⟨⟨hy,hx⟩,yx,walk_reverse path⟩))

theorem project_canonical {live : List Nat} {a b : Edges} :
    project live a = project live b ↔ Agrees live a b := by
  constructor
  · intro same x hx y hy
    have before := project_exact live a x hx y hy
    rw [same] at before
    exact before.symm.trans (project_exact live b x hx y hy)
  · intro same
    apply List.filter_congr
    rintro ⟨x,y⟩ used
    obtain ⟨hx,hy⟩ := mem_pairs.mp used
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,connected_exact,and_congr_right_iff]
    exact fun _ => same x hx y hy

theorem project_update {live next : List Nat} {g extra : Edges} (smaller : next ⊆ live)
    (scope : Within live extra) :
    project next (project live g ++ extra) = project next (g ++ extra) :=
  project_canonical.mpr (agrees_smaller (append_agrees (project_exact live g) scope) smaller)

theorem project_within (live : List Nat) (g : Edges) : Within live (project live g) :=
  fun ⟨_,_⟩ used => (project_edge.mp used).1

private theorem nontrivial_target {names : List Nat} {g : Edges} {x y : Nat}
    (scope : Within names g) (path : Walk g x y) (different : x ≠ y) : y ∈ names := by
  cases path with
  | refl => exact (different rfl).elim
  | tail _ hop => exact hop.elim (fun h => (scope _ h).2) (fun h => (scope _ h).1)

theorem agrees_add_isolated {past live larger : List Nat} {a b : Edges}
    (scopeA : Within past a) (scopeB : Within past b) (same : Agrees live a b)
    (shared : ∀ x ∈ larger, x ∈ past → x ∈ live) :
    Agrees larger a b := by
  intro x hx y hy
  by_cases eq : x = y
  · subst y
    exact ⟨fun _ => .refl,fun _ => .refl⟩
  · have located {g : Edges} (scope : Within past g) (walk : Walk g x y) : x ∈ live ∧ y ∈ live :=
      ⟨shared x hx (nontrivial_target scope (walk_reverse walk) (fun h => eq h.symm)),
        shared y hy (nontrivial_target scope walk eq)⟩
    constructor
    · intro walk
      obtain ⟨xIn,yIn⟩ := located scopeA walk
      exact (same x xIn y yIn).mp walk
    · intro walk
      obtain ⟨xIn,yIn⟩ := located scopeB walk
      exact (same x xIn y yIn).mpr walk

def withPins (pins : Ports.Ends) (names : List Nat) : List Nat := pins.1 :: pins.2 :: names

def boundary (pins : Ports.Ends) (past future : List Nat) : List Nat :=
  (withPins pins (past.filter future.contains)).dedup

theorem mem_boundary {pins : Ports.Ends} {past future : List Nat} {x : Nat} :
    x ∈ boundary pins past future ↔ x = pins.1 ∨ x = pins.2 ∨ x ∈ past ∧ x ∈ future := by
  simp [boundary,withPins]

theorem boundary_update {pins : Ports.Ends} {past future next : List Nat} {g extra : Edges}
    (prefixScope : Within past g) (extraScope : Within future extra) (nextScope : next ⊆ withPins pins future) :
    project next (project (boundary pins past future) g ++ extra) = project next (g ++ extra) := by
  let live := boundary pins past future
  have inPast : live ⊆ withPins pins past := by
    intro x h
    simp only [withPins,List.mem_cons]
    exact (mem_boundary.mp h).imp id (fun rest => rest.imp id And.left)
  have addPins {ns : List Nat} {x : Nat} (h : x ∈ ns) : x ∈ withPins pins ns := by
    simp [withPins,h]
  have scopeProjected : Within (withPins pins past) (project live g) :=
    fun e used => (project_within live g e used).imp (fun h => inPast h) (fun h => inPast h)
  have scopeOriginal : Within (withPins pins past) g :=
    fun e used => (prefixScope e used).imp addPins addPins
  have extAgree : Agrees (withPins pins future) (project live g) g := by
    apply agrees_add_isolated scopeProjected scopeOriginal (project_exact live g)
    intro x inFuture inPrefix
    simp only [withPins,List.mem_cons] at inFuture inPrefix
    exact mem_boundary.mpr (by tauto)
  have allExtra : Within (withPins pins future) extra :=
    fun e used => (extraScope e used).imp addPins addPins
  exact project_canonical.mpr (agrees_smaller (append_agrees extAgree allExtra) nextScope)

theorem project_size (live : List Nat) (g : Edges) : (project live g).length ≤ live.length ^ 2 := by
  have pairsCount : (pairs live).length = live.length * live.length := by
    simp [pairs,List.length_flatMap]
  exact (List.length_filter_le ..).trans (by rw [pairsCount,pow_two])

private theorem safe_orientation {g : Edges} {s t x y : Nat} (pins : ¬ Walk g s t) (different : ¬ Walk g x y) :
    (¬ Walk g t x ∧ ¬ Walk g s y) ∨ (¬ Walk g t y ∧ ¬ Walk g s x) := by
  have f₁ : ¬ (Walk g t x ∧ Walk g t y) :=
    fun h => different ((walk_reverse h.1).trans h.2)
  have f₂ : ¬ (Walk g t x ∧ Walk g s x) :=
    fun h => pins (h.2.trans (walk_reverse h.1))
  have f₃ : ¬ (Walk g s y ∧ Walk g t y) :=
    fun h => pins (h.1.trans (walk_reverse h.2))
  have f₄ : ¬ (Walk g s y ∧ Walk g s x) :=
    fun h => different ((walk_reverse h.2).trans h.1)
  classical
  tauto

private theorem stays_separate {g : Edges} {s t x y : Nat} (pins : ¬ Walk g s t)
    (different : ¬ Walk g x y) (noT : ¬ Walk g t x) (noS : ¬ Walk g s y) :
    ¬ Walk (g++[(s,x),(t,y)]) s t := by
  let color : Nat → Bool := fun z => connected g s z || connected g x z
  have zero {u v : Nat} (off : ¬ Walk g u v) : connected g u v = false :=
    Bool.eq_false_iff.mpr (fun h => off ((connected_exact ..).mp h))
  have refl (u : Nat) : connected g u u = true := (connected_exact ..).mpr .refl
  have atS : color s = true := by simp [color,refl]
  have atX : color x = true := by simp [color,refl]
  have atT : color t = false := by simp [color,zero pins,zero (fun h => noT (walk_reverse h))]
  have atY : color y = false := by simp [color,zero noS,zero different]
  have respect : Anchors.Respect (g++[(s,x),(t,y)]) color := by
    intro e used
    rcases List.mem_append.mp used with earlier | extra
    · exact congrArg₂ Bool.or (Ports.Wide.component_assignment g s e earlier)
        (Ports.Wide.component_assignment g x e earlier)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
      rcases extra with rfl | rfl
      · exact atS.trans atX.symm
      · exact atT.trans atY.symm
  exact fun path => Bool.noConfusion (atS.symm.trans ((Anchors.path_equal respect path).trans atT))

private theorem joins {g : Edges} {s t x y : Nat} (h : Walk g x y) :
    Walk (g++[(s,x),(t,y)]) s t := by
  let f : Edges := g++[(s,x),(t,y)]
  have first : Arc f s x := .inl (List.mem_append_right _ (by simp))
  have last : Arc f y t := .inr (List.mem_append_right _ (by simp))
  exact ((Relation.ReflTransGen.single first).trans (walk_mono (fun _ ha => List.mem_append_left _ ha) h)).tail last

theorem two_edges_distinguish {live : List Nat} {a b : Edges} {s t x y : Nat}
    (sIn : s ∈ live) (tIn : t ∈ live) (xIn : x ∈ live) (yIn : y ∈ live)
    (separated : ¬ Walk b s t) (connectA : Walk a x y) (notB : ¬ Walk b x y) :
    ∃ extra, extra.length = 2 ∧ Within live extra ∧ Walk (a++extra) s t ∧ ¬ Walk (b++extra) s t := by
  have support {u v : Nat} (hu : u ∈ live) (hv : v ∈ live) : Within live [(s,u),(t,v)] := by
    intro e used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact ⟨sIn,hu⟩
    · exact ⟨tIn,hv⟩
  rcases safe_orientation separated notB with ⟨noT,noS⟩ | ⟨noT,noS⟩
  · exact ⟨_,rfl,support xIn yIn,joins connectA,stays_separate separated notB noT noS⟩
  · exact ⟨_,rfl,support yIn xIn,joins (walk_reverse connectA),
      stays_separate separated (fun h => notB (walk_reverse h)) noT noS⟩

theorem continuation_exact {live : List Nat} {a b : Edges} {s t : Nat}
    (sIn : s ∈ live) (tIn : t ∈ live) (sepA : ¬ Walk a s t) (sepB : ¬ Walk b s t) :
    Agrees live a b ↔ ∀ extra : Edges, extra.length ≤ 2 → Within live extra →
      (Walk (a++extra) s t ↔ Walk (b++extra) s t) := by
  constructor
  · exact fun same _ _ inside => append_agrees same inside s sIn t tIn
  · intro same x hx y hy
    constructor
    · intro yes
      by_contra no
      obtain ⟨extra,count,inside,hit,miss⟩ := two_edges_distinguish sIn tIn hx hy sepB yes no
      exact miss ((same extra (by omega) inside).mp hit)
    · intro yes
      by_contra no
      obtain ⟨extra,count,inside,hit,miss⟩ := two_edges_distinguish sIn tIn hx hy sepA yes no
      exact miss ((same extra (by omega) inside).mpr hit)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev G := encList E

theorem pairs_poly : ComputableInPolyTime pairs V G := by
  have group : ComputableInPolyTime (fun p : List Nat × Nat => p.1.map ((p.2,·))) (encPair V N) G :=
    mapWithInput (f := fun (p : List Nat × Nat) y => (p.2,y))
      (fst V N) ((fst (encPair V N) N).snd'.prod (snd (encPair V N) N))
  exact flatMapWithInput (f := fun (vs : List Nat) x => vs.map ((x,·))) id' group

theorem boundary_poly :
    ComputableInPolyTime (fun p : Ports.Ends × (List Nat × List Nat) =>
      boundary p.1 p.2.1 p.2.2) (encPair E (encPair V V)) V := by
  let ctx := encPair E (encPair V V)
  let pins := fst E (encPair V V)
  let future := (fst ctx N).snd'.snd'
  let names := snd ctx N
  have retained := filterWithInput
    (test := fun (p : Ports.Ends × (List Nat × List Nat)) v => p.2.2.contains v)
    (snd E (encPair V V)).fst' (contains future names)
  exact (AutarkyProfile.dedup_poly N).comp (cons' pins.fst' (cons' pins.snd' retained))

section
attribute [local irreducible] connected pairs
set_option maxHeartbeats 1200000

theorem project_poly :
    ComputableInPolyTime (fun p : List Nat × Edges => project p.1 p.2) (encPair V G) G := by
  let ctx := encPair V G
  let cut := (fst ctx E).snd'
  let e := snd ctx E
  have walks : ComputableInPolyTime (fun p : (List Nat × Edges) × Link => connected p.1.2 p.2.1 p.2.2)
      (encPair ctx E) encBool := Merge.connected_poly.comp (cut.prod e)
  have keep := bool_and' (binary_lt' e.fst' e.snd') walks
  exact filterWithInput (test := fun (p : List Nat × Edges) e =>
    Decidable.decide (e.1 < e.2) && connected p.2 e.1 e.2)
    (pairs_poly.comp (fst V G)) keep

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier
