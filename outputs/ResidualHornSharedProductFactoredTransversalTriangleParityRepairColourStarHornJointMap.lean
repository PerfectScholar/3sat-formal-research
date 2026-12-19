import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointExtension

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (adjacent adjacent_iff adjacent_symm)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

/-- A vertex map preserving membership and adjacency. The list order may change. -/
def MapsGraph (g h : ColourGraph) (name : Nat → Nat) : Prop :=
  (∀ x ∈ g.1, name x ∈ h.1) ∧ (∀ e ∈ g.2, adjacent h (name e.1) (name e.2) = true)

def mapTest (name : Nat → Nat) (t : Test) : Test := (t.1,(name t.2.1,name t.2.2))

private def mapKey (name : Nat → Nat) (n : Nat) : Nat :=
  let code := n.unpair
  let ends := code.2.unpair
  atom (code.1 != 0) (name ends.1) (name ends.2)

@[simp] private theorem map_atom (name : Nat → Nat) (kind : Bool) (u v : Nat) :
    mapKey name (atom kind u v) = atom kind (name u) (name v) := by
  unfold mapKey atom
  cases kind <;> simp [Nat.unpair_pair]

@[simp] private theorem map_atomOf (name : Nat → Nat) (t : Test) :
    mapKey name (atomOf t) = atomOf (mapTest name t) :=
  map_atom name t.1 t.2.1 t.2.2

@[simp] private theorem map_other (name : Nat → Nat) (t : Test) :
    mapTest name (other t) = other (mapTest name t) := rfl

private def mapRule (name : Nat → Nat) (r : Rule) : Rule :=
  (r.1.map (mapKey name),r.2.map (mapKey name))

private theorem map_adjacent {g h : ColourGraph} {name : Nat → Nat}
    (maps : MapsGraph g h name) {u v : Nat} (edge : adjacent g u v = true) :
    adjacent h (name u) (name v) = true := by
  rcases adjacent_iff.mp edge with forward | backward
  · exact maps.2 (u,v) forward
  · exact (adjacent_symm h _ _).trans (maps.2 (v,u) backward)

private theorem map_star {g h : ColourGraph} {name : Nat → Nat} (maps : MapsGraph g h name)
    {u v w : Nat} (star : hasStar g (u,v,w) = true) : hasStar h (name u,name v,name w) = true := by
  obtain ⟨c,live,first,second,third⟩ := has_star_exact.mp star
  exact has_star_exact.mpr ⟨name c,maps.1 c live,map_adjacent maps first,
    map_adjacent maps second,map_adjacent maps third⟩

private theorem maps_rule {g h : ColourGraph} {name : Nat → Nat} (maps : MapsGraph g h name)
    {rule : Rule} (used : rule ∈ rules g) : mapRule name rule ∈ rules h := by
  have live {x : Nat} (seen : x ∈ g.1.dedup) : name x ∈ h.1.dedup :=
    List.mem_dedup.mpr (maps.1 x (List.mem_dedup.mp seen))
  simp only [rules,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter] at used ⊢
  rcases used with ⟨x,inG,record⟩ | ⟨⟨u,v⟩,edge,record⟩ | ⟨⟨u,v⟩,inG,record⟩ |
    ⟨⟨u,v,w⟩,inG,record⟩ | ⟨⟨u,v,w⟩,⟨inG,star⟩,rfl⟩
  · refine .inl ⟨name x,live inG,?_⟩
    have transport := List.mem_map_of_mem (f := mapRule name) record
    simpa [factsAt,mapRule] using transport
  · have copied : mapRule name rule ∈ across (name u,name v) := by
      have transport := List.mem_map_of_mem (f := mapRule name) record
      simpa [across,mapRule] using transport
    rcases adjacent_iff.mp (maps.2 (u,v) edge) with same | reverse
    · exact .inr (.inl ⟨(name u,name v),same,copied⟩)
    · exact .inr (.inl ⟨(name v,name u),reverse,by simpa [across,or_comm] using copied⟩)
  · obtain ⟨a,b⟩ := mem_pairs.mp inG
    refine .inr (.inr (.inl ⟨(name u,name v),mem_pairs.mpr ⟨live a,live b⟩,?_⟩))
    have transport := List.mem_map_of_mem (f := mapRule name) record
    simpa [symmetric,mapRule] using transport
  · obtain ⟨a,b,c⟩ := mem_triples.mp inG
    refine .inr (.inr (.inr (.inl ⟨(name u,name v,name w),mem_triples.mpr ⟨live a,live b,live c⟩,?_⟩)))
    have transport := List.mem_map_of_mem (f := mapRule name) record
    simpa [tripleRules,mapRule] using transport
  · obtain ⟨a,b,c⟩ := mem_triples.mp inG
    exact .inr (.inr (.inr (.inr ⟨(name u,name v,name w),
      ⟨mem_triples.mpr ⟨live a,live b,live c⟩,map_star maps star⟩,by simp [mapRule,starRule]⟩)))

theorem board_pullback {g h : ColourGraph} {name : Nat → Nat} (maps : MapsGraph g h name)
    {v : Nat → Bool} (model : (board h).eval v = true) : (board g).eval (v ∘ mapKey name) = true := by
  apply (board_exact _ _).mpr
  intro rule used premise
  have derived := (board_exact _ _).mp model _ (maps_rule maps used) (by
    intro key listed
    obtain ⟨k,found,rfl⟩ := List.mem_map.mp listed
    exact premise k found)
  simpa [mapRule,Option.map_map] using derived

theorem rejects_under_map {g h : ColourGraph} {name : Nat → Nat} (maps : MapsGraph g h name)
    {q : Query} (rejected : rejects (board g) q = true) :
    rejects (board h) (mapTest name q.1,mapTest name q.2) = true := by
  have no : HornSAT.solve (trial (board h) (mapTest name q.1,mapTest name q.2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,v,model⟩ := (HornSAT.solve_eq_true_iff _).mp yes
    obtain ⟨a,b,source⟩ := trial_exact.mp model
    have yes' := (HornSAT.solve_eq_true_iff _).mpr ⟨trial_horn (board_horn g) q,v ∘ mapKey name,
      trial_exact.mpr ⟨by simpa using a,by simpa using b,board_pullback maps source⟩⟩
    simp [rejects,yes'] at rejected
  simp [rejects,no]

private theorem target_under_map {g h : ColourGraph} {name : Nat → Nat} (maps : MapsGraph g h name)
    {t : Test} (used : t ∈ targets g) : mapTest name t ∈ targets h := by
  obtain ⟨k,u,v⟩ := t
  obtain ⟨⟨a,b⟩,ends,listed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  have eq : u = a ∧ v = b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
    exact listed.elim And.right And.right
  obtain ⟨rfl,rfl⟩ := eq
  obtain ⟨ha,hb⟩ := mem_pairs.mp ends
  exact target_listed k (maps.1 _ (List.mem_dedup.mp ha)) (maps.1 _ (List.mem_dedup.mp hb))

theorem compiled_pullback {g h : ColourGraph} {name : Nat → Nat} (maps : MapsGraph g h name)
    {v : Nat → Bool} (model : (compiled h).eval v = true) : (compiled g).eval (v ∘ mapKey name) = true := by
  unfold compiled
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨board_pullback maps (compiled_keeps_board model),?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c used
  obtain ⟨q,chosen,rfl⟩ := List.mem_map.mp used
  obtain ⟨qListed,qFails⟩ := List.mem_filter.mp chosen
  obtain ⟨first,second⟩ := mem_combinations.mp qListed
  have atImage := compiled_carries_implication
    (mem_combinations.mpr ⟨target_under_map maps first,target_under_map maps second⟩)
    (rejects_under_map maps qFails) model
  exact implication_exact.mpr (by simpa using atImage)

theorem opposite_trial_under_map {g h : ColourGraph} {name : Nat → Nat} (maps : MapsGraph g h name)
    {t : Test} (failed : HornSAT.solve (negateTest (compiled g) t) = false) :
    HornSAT.solve (negateTest (compiled h) (mapTest name t)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,v,live⟩ := (HornSAT.solve_eq_true_iff _).mp yes
  obtain ⟨assumption,model⟩ := negate_eval.mp live
  have survives := (HornSAT.solve_eq_true_iff _).mpr ⟨negate_horn (compiled_horn g) t,
    v ∘ mapKey name,negate_eval.mpr ⟨by simpa using assumption,compiled_pullback maps model⟩⟩
  rw [failed] at survives
  cases survives

theorem portable_refutation_under_map {g h : ColourGraph} {name : Nat → Nat} (maps : MapsGraph g h name)
    {t : Test} (listed : other t ∈ targets g)
    (first : HornSAT.solve (negateTest (compiled g) t) = false)
    (second : HornSAT.solve (negateTest (compiled g) (other t)) = false) :
    HornSAT.solve (finish h) = false := by
  refine opposite_trials_refute (t := mapTest name t) ?_ (opposite_trial_under_map maps first) ?_
  · simpa using target_under_map maps listed
  · simpa using opposite_trial_under_map maps second

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint