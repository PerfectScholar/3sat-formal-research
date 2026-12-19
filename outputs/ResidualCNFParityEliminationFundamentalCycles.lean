import ResidualCNFParityEliminationSupportForestBasis
import ResidualCNFParityEliminationSupportSeparatorsNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

def difference (e : Edge) : Eqn := ⟨[e.1,e.2],true⟩

def experiment (tree : List Edge) (e t : Edge) : Equations :=
  difference e :: testedRows tree t

def depends (tree : List Edge) (e t : Edge) : Bool := XORSAT.solve (experiment tree e t)

def path (tree : List Edge) (e : Edge) : List Edge := tree.filter (depends tree e)

def key (e : Edge) : Nat := port (edgeId e)

def row (tree : List Edge) (e : Edge) : Eqn := ⟨key e :: (path tree e).map key,false⟩

def chords (full tree : List Edge) : List Edge := full.filter (fun e => !tree.contains e)

def build (edges : List Edge) : Equations :=
  let tree := greedyTree edges
  (chords edges tree).map (row tree)

theorem key_injective : Function.Injective key := by
  intro e d same
  have equal : edgeId e = edgeId d := by
    change 2 * edgeId e + 1 = 2 * edgeId d + 1 at same
    omega
  change Nat.pair e.1 e.2 = Nat.pair d.1 d.2 at equal
  exact Prod.ext (Nat.pair_eq_pair.mp equal).1 (Nat.pair_eq_pair.mp equal).2

theorem experiment_holds (tree : List Edge) (e t : Edge) (p : Potential) :
    (experiment tree e t).Holds p ↔ edgeBit p e = true ∧ Realizes tree (unitLabel t) p := by
  simp only [experiment,AffineSystem.Holds,List.forall_mem_cons,difference,testedRows,List.forall_mem_map,
    AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,
    Realizes,edgeBit]

private noncomputable def unitPotential {tree : List Edge} (forest : Forest tree) (t : Edge) : Potential :=
  Classical.choose (forest_realizes forest (unitLabel t))

private theorem unitPotential_labels {tree : List Edge} (forest : Forest tree) (t : Edge) :
    Realizes tree (unitLabel t) (unitPotential forest t) :=
  Classical.choose_spec (forest_realizes forest (unitLabel t))

private theorem depends_eval {tree : List Edge} (forest : Forest tree) {e : Edge}
    (joined : Linked tree e.1 e.2) (t : Edge) :
    depends tree e t = edgeBit (unitPotential forest t) e := by
  apply Bool.eq_iff_iff.mpr
  rw [depends,XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨different,labels⟩ := (experiment_holds tree e t a).mp fit
    exact (linked_labels_agree (fun d hd =>
      (unitPotential_labels forest t d hd).trans (labels d hd).symm) joined).trans different
  · intro differs
    exact ⟨_,(experiment_holds tree e t _).mpr ⟨differs,unitPotential_labels forest t⟩⟩

private theorem bit_sum (ps : List Potential) (e : Edge) :
    edgeBit (fun v => (ps.map (fun p => p v)).sum) e = (ps.map (fun p => edgeBit p e)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [edgeBit,List.map_cons,List.sum_cons,← Bool.add_eq_xor] at ih ⊢
    rw [← ih]
    ac_rfl

private theorem sum_unit {es : List Edge} (nd : es.Nodup) (t : Edge) :
    (es.map (unitLabel t)).sum = es.contains t := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih tail,List.contains_cons]
    by_cases eq : e = t
    · subst e
      simp [unitLabel,fresh,Bool.zero_eq_false]
    · have test : (t == e) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      simp [unitLabel,eq,test,← Bool.zero_eq_false]

private theorem sum_swap {A : Type} (xs : List A) (keep take : A → Bool) :
    ((xs.filter keep).map take).sum = ((xs.filter take).map keep).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases keepX : keep x <;> cases takeX : take x <;>
      simp [keepX,takeX,ih,Bool.zero_eq_false]

theorem path_eval {tree : List Edge} (forest : Forest tree) (nd : tree.Nodup)
    {e : Edge} (joined : Linked tree e.1 e.2) (p : Potential) :
    edgeBit p e = ((path tree e).map (edgeBit p)).sum := by
  let live := tree.filter (edgeBit p)
  let guess : Potential := fun v => (live.map (fun t => unitPotential forest t v)).sum
  have sum (d : Edge) : edgeBit guess d = (live.map (fun t => edgeBit (unitPotential forest t) d)).sum := by
    have merge := bit_sum (live.map (unitPotential forest)) d
    simp only [List.map_map] at merge
    exact merge
  have treeBits (d : Edge) (seen : d ∈ tree) : edgeBit p d = edgeBit guess d := by
    rw [sum]
    have exactUnits : (live.map fun t => edgeBit (unitPotential forest t) d) =
        live.map (unitLabel d) := by
      apply List.map_congr_left
      intro t _
      rw [unitPotential_labels forest t d seen]
      simp only [unitLabel,eq_comm]
    rw [exactUnits,sum_unit (nd.filter _)]
    apply Bool.eq_iff_iff.mpr
    simp [seen]
  calc
    edgeBit p e = edgeBit guess e := linked_labels_agree treeBits joined
    _ = (live.map (depends tree e)).sum := by
      rw [sum]
      exact congrArg List.sum (List.map_congr_left (fun t _ => (depends_eval forest joined t).symm))
    _ = ((path tree e).map (edgeBit p)).sum := sum_swap tree _ _

theorem dependency_iff_disconnection {tree : List Edge} (forest : Forest tree) (nd : tree.Nodup)
    {e : Edge} (joined : Linked tree e.1 e.2) (t : Edge) :
    depends tree e t = true ↔ ¬ Linked (tree.filter (fun d => d != t)) e.1 e.2 := by
  let rest := tree.filter (fun d => d != t)
  constructor
  · intro yes pathWithout
    have zero := linked_zero (p := unitPotential forest t) (edges := rest) (fun d hd => by
      obtain ⟨seen,ne⟩ := List.mem_filter.mp hd
      have fresh : d ≠ t := by simpa using ne
      rw [unitPotential_labels forest t d seen]
      simp [unitLabel,fresh]) pathWithout
    rw [depends_eval forest joined,edgeBit,zero] at yes
    simp at yes
  · intro separated
    classical
    let a : Potential := fun v => decide (Linked rest e.1 v)
    have used (d : Edge) (inRest : d ∈ rest) : edgeBit a d = false := by
      have link : Linked rest d.1 d.2 := Relation.EqvGen.rel d.1 d.2 inRest
      have same : Linked rest e.1 d.1 ↔ Linked rest e.1 d.2 :=
        ⟨fun h => Relation.EqvGen.trans _ _ _ h link,
          fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ link)⟩
      simp [edgeBit,a,same]
    have ends : edgeBit a e = true := by
      have self : Linked rest e.1 e.1 := Relation.EqvGen.refl _
      change ¬ Linked rest e.1 e.2 at separated
      simp [edgeBit,a,self,separated]
    by_contra missing
    have allZero : ∀ d ∈ path tree e, edgeBit a d = false := by
      intro d hd
      obtain ⟨seen,needed⟩ := List.mem_filter.mp hd
      have diff : d ≠ t := by
        rintro rfl
        exact missing needed
      exact used d (List.mem_filter.mpr ⟨seen,by simpa using diff⟩)
    have zero : ((path tree e).map (edgeBit a)).sum = false := by
      rw [List.map_congr_left (fun d used => allZero d used)]
      induction path tree e with
      | nil => rfl
      | cons v rest ih => rw [List.map_cons,List.sum_cons,ih]; rfl
    rw [path_eval forest nd joined a,zero] at ends
    contradiction

theorem path_local {tree region : List Edge} (forest : Forest tree) (nd : tree.Nodup)
    {e : Edge} (joined : Linked tree e.1 e.2)
    (inside : region ⊆ tree) (localLink : Linked region e.1 e.2) :
    path tree e ⊆ region := by
  intro t ht
  obtain ⟨_,needed⟩ := List.mem_filter.mp ht
  by_contra excludes
  apply (dependency_iff_disconnection forest nd joined t).mp needed
  exact Relation.EqvGen.mono (fun u v origin =>
    List.mem_filter.mpr ⟨inside origin,by simpa using (show (u,v) ≠ t from
      fun eq => excludes (eq ▸ origin))⟩) _ _ localLink

private theorem row_exact (tree : List Edge) (e : Edge) (a : Nat → Bool) :
    (row tree e).Holds a ↔ a (key e) = ((path tree e).map (fun d => a (key d))).sum := by
  simp only [row,AffineEquation.Holds,List.map_cons,List.sum_cons,List.map_map]
  change a (key e) + ((path tree e).map (fun d => a (key d))).sum = false ↔ _
  generalize (((path tree e).map fun d => a (key d)).sum) = x
  cases a (key e) <;> cases x <;> decide

theorem build_exact {edges : List Edge} (distinct : edges.Nodup) (a : Nat → Bool) :
    (build edges).Holds a ↔ realized edges a := by
  let tree := greedyTree edges
  have basis : Spanning edges tree := greedyTree_spans distinct
  have forest := basis.forest
  change AffineSystem.Holds ((chords edges tree).map (row tree)) a ↔ _
  constructor
  · intro all
    obtain ⟨p,treeLabels⟩ := forest_realizes forest (fun e => a (key e))
    refine ⟨p,?_⟩
    intro e used
    by_cases belongs : e ∈ tree
    · exact treeLabels e belongs
    · have off : e ∈ chords edges tree := List.mem_filter.mpr ⟨used,by simpa using belongs⟩
      have required := (row_exact tree e a).mp (all _ (List.mem_map_of_mem off))
      have same : ((path tree e).map (edgeBit p)).sum =
          ((path tree e).map (a ∘ key)).sum := congrArg List.sum
        (List.map_congr_left (fun d hd => treeLabels d (List.mem_filter.mp hd).1))
      exact ((path_eval forest (forest_nodup forest) (basis.path e used) p).trans same).trans required.symm
  · rintro ⟨p,labels⟩ r hr
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp hr
    have inFull := (List.mem_filter.mp used).1
    apply (row_exact tree e a).mpr
    have same : edgeBit p e = a (key e) := labels e inFull
    rw [← same,path_eval forest (forest_nodup forest) (basis.path e inFull) p]
    apply congrArg List.sum
    exact List.map_congr_left (fun d hd => labels d (basis.subset.subset (List.mem_filter.mp hd).1))

theorem build_cycle_equiv {edges : List Edge} (distinct : edges.Nodup) (a : Nat → Bool) :
    (build edges).Holds a ↔ (cycleBoard edges).Holds a :=
  (build_exact distinct a).trans (cycleBoard_exact edges a).symm


theorem path_local_of_retract {tree region : List Edge} (forest : Forest tree) (nd : tree.Nodup)
    {e : Edge} (joined : Linked tree e.1 e.2) (inside : region ⊆ tree) (retract : Nat → Nat)
    (ends : retract e.1 = e.1 ∧ retract e.2 = e.2)
    (edgeRule : ∀ d ∈ tree, retract d.1 = retract d.2 ∨ (retract d.1,retract d.2) ∈ region) :
    path tree e ⊆ region := by
  apply path_local forest nd joined inside
  have mapped {u v : Nat} (p : Linked tree u v) : Linked region (retract u) (retract v) := by
    induction p with
    | rel x y used =>
      rcases edgeRule (x,y) used with same | here
      · rw [same]
        exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ here
    | refl => exact Relation.EqvGen.refl _
    | symm x y _ step => exact Relation.EqvGen.symm _ _ step
    | trans x y z _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  simpa only [ends.1,ends.2] using mapped joined

theorem build_count {edges : List Edge} (distinct : edges.Nodup) :
    (build edges).length + (greedyTree edges).length = edges.length := by
  let tree := greedyTree edges
  have basis : Spanning edges tree := greedyTree_spans distinct
  have picked : (edges.filter tree.contains).Perm tree := by
    apply (List.perm_ext_iff_of_nodup (distinct.filter _) (forest_nodup basis.forest)).mpr
    intro e
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun he => ⟨basis.subset.subset he,he⟩⟩
  simp only [build,List.length_map]
  change (chords edges tree).length + tree.length = edges.length
  rw [← picked.length_eq,chords]
  suffices lengths : ∀ xs : List Edge,
      (xs.filter (fun e => !tree.contains e)).length + (xs.filter tree.contains).length = xs.length from lengths edges
  intro xs
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    cases bit : tree.contains e <;>
      simp only [List.filter_cons,bit,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
        List.length_cons] <;> omega

theorem row_width (tree : List Edge) (e : Edge) : (row tree e).vars.length ≤ tree.length + 1 := by
  simp only [row,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (List.length_filter_le _ _)

def pulse (e : Edge) (v : Nat) : Bool := v == key e

theorem chord_isolates {edges : List Edge} {e d : Edge}
    (offTree : e ∉ greedyTree edges) :
    (row (greedyTree edges) d).Holds (pulse e) ↔ d ≠ e := by
  have interior (t : Edge) (ht : t ∈ path (greedyTree edges) d) : pulse e (key t) = false := by
    have seen := (List.mem_filter.mp ht).1
    have diff : key t ≠ key e := fun eq => offTree ((key_injective eq) ▸ seen)
    simpa [pulse] using diff
  have sum : ((path (greedyTree edges) d).map (fun t => pulse e (key t))).sum = false := by
    rw [List.map_congr_left (fun t ht => interior t ht)]
    induction path (greedyTree edges) d with
    | nil => rfl
    | cons t ts ih => rw [List.map_cons,List.sum_cons,ih]; rfl
  rw [row_exact,sum]
  have detect : pulse e (key d) = true ↔ d = e := by
    simp only [pulse,beq_iff_eq,key_injective.eq_iff]
  exact ⟨fun no same => Bool.noConfusion (no.symm.trans (detect.mpr same)),
    fun no => Bool.eq_false_iff.mpr (no ∘ detect.mp)⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental
