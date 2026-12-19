import ResidualProbeSharedSeedPairCoverEliminateNative
import ResidualProbeSharedSeedPairCoverSeparatorPackingNative

/-! Equal port demands share one Boolean label. Implications suffice by monotonicity of cached prices. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand

open Cslib.Logic.PL Cslib.Complexity
open CoverPlateau (ports readCost eligibleCosts minFold_spec)
open CoverAdditive (Factor Factors factorCost forced)
open CoverSeparator (Plan)
open CoverEliminate (Table Network tableOf project read)

abbrev Requirement := Bool × List Nat

def adjacentPorts (g : Edges) (part : List Nat) (x : Nat) : List Nat :=
  (ports g part).filter fun z => adjacent g z x

def requirement (g : Edges) (cut part : List Nat) (x : Nat) : Requirement :=
  let neighbors := adjacentPorts g part x
  if neighbors.any (fun z => !cut.contains z) then (true,[]) else (false,neighbors)

def needed (selected : List Nat) (r : Requirement) : Bool :=
  r.1 || r.2.any fun z => !selected.contains z

theorem requirement_exact (g : Edges) (cut part selected : List Nat) (x : Nat)
    (legal : selected ⊆ cut) :
    needed selected (requirement g cut part x) =
      (ports g part).any (fun z => !selected.contains z && adjacent g z x) := by
  let neighbors := adjacentPorts g part x
  cases outside : neighbors.any (fun z => !cut.contains z) with
  | false =>
    change needed selected (if neighbors.any (fun z => !cut.contains z)
      then (true,[]) else (false,neighbors)) = _
    rw [outside]
    apply Bool.eq_iff_iff.mpr
    simp [needed,neighbors,adjacentPorts,List.any_eq_true,and_comm]
  | true =>
    change needed selected (if neighbors.any (fun z => !cut.contains z)
      then (true,[]) else (false,neighbors)) = _
    rw [outside]
    have always : (ports g part).any (fun z => !selected.contains z && adjacent g z x) = true := by
      obtain ⟨z,where_,away⟩ := List.any_eq_true.mp outside
      obtain ⟨member,edge⟩ := List.mem_filter.mp where_
      have missing : z ∉ selected := fun h => by simp [legal h] at away
      exact List.any_eq_true.mpr ⟨z,member,by simp [missing,edge]⟩
    rw [always]
    rfl

theorem readCost_mono {rows : CoverPlateau.CostRows} {fallback : Nat} {a b : List Nat}
    (included : a ⊆ b) : readCost rows fallback a ≤ readCost rows fallback b := by
  obtain ⟨member,_⟩ := minFold_spec (eligibleCosts rows b) fallback
  apply (minFold_spec (eligibleCosts rows a) fallback).2
  rcases List.mem_cons.mp member with head | tail
  · exact List.mem_cons.mpr (.inl head)
  · apply List.mem_cons_of_mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp tail
    have tests := List.mem_filter.mp hr
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨tests.1,List.all_eq_true.mpr
      (fun x hx => List.all_eq_true.mp tests.2 x (included hx))⟩,eq⟩

def original (x : Nat) : Nat := 2*x

def flag (keys : List Requirement) (r : Requirement) : Nat := 2*(keys.idxOf r)+1

theorem original_injective : Function.Injective original := by
  intro x y eq
  unfold original at eq
  omega

theorem flag_disjoint (keys : List Requirement) (r : Requirement) (x : Nat) :
    flag keys r ≠ original x := by
  unfold flag original
  omega

theorem flag_injective {keys : List Requirement} {r s : Requirement} (inside : r ∈ keys)
    (eq : flag keys r = flag keys s) : r = s := by
  unfold flag at eq
  exact (List.idxOf_inj inside).mp (by omega)

def requirements (g : Edges) (p : Plan) : List Requirement :=
  (p.2.flatMap fun f => f.1.map (requirement g p.1.1 f.1)).dedup

theorem requirement_mem {g : Edges} {p : Plan} {f : Factor} {x : Nat}
    (factor : f ∈ p.2) (inside : x ∈ f.1) :
    requirement g p.1.1 f.1 x ∈ requirements g p :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f,factor,List.mem_map_of_mem inside⟩)

def selected (cut picked : List Nat) : List Nat := cut.filter fun x => picked.contains (original x)

def extend (keys : List Requirement) (chosen : List Nat) : List Nat :=
  chosen.map original ++ (keys.filter (needed chosen)).map (flag keys)

theorem mem_extend_original (keys : List Requirement) (chosen : List Nat) (x : Nat) :
    original x ∈ extend keys chosen ↔ x ∈ chosen := by
  constructor
  · intro h
    rcases List.mem_append.mp h with old | auxiliary
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp old
      exact original_injective eq ▸ hy
    · obtain ⟨r,_,eq⟩ := List.mem_map.mp auxiliary
      exact (flag_disjoint keys r x eq).elim
  · intro hx
    exact List.mem_append_left _ (List.mem_map_of_mem hx)

theorem mem_extend_flag {keys : List Requirement} {r : Requirement} (inside : r ∈ keys)
    (chosen : List Nat) : flag keys r ∈ extend keys chosen ↔ needed chosen r = true := by
  constructor
  · intro h
    rcases List.mem_append.mp h with old | auxiliary
    · obtain ⟨x,_,eq⟩ := List.mem_map.mp old
      exact (flag_disjoint keys r x eq.symm).elim
    · obtain ⟨s,hs,eq⟩ := List.mem_map.mp auxiliary
      exact (flag_injective inside eq.symm) ▸ (List.mem_filter.mp hs).2
  · intro h
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨inside,h⟩))

theorem selected_extend {keys : List Requirement} {cut chosen : List Nat}
    (unique : cut.Nodup) (sub : chosen.Sublist cut) :
    selected cut (extend keys chosen) = chosen := by
  have same : (fun x => (extend keys chosen).contains (original x)) = chosen.contains := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using mem_extend_original keys chosen x
  unfold selected
  rw [same]
  have onChosen : chosen.filter chosen.contains = chosen :=
    List.filter_eq_self.mpr (fun _ member => List.contains_iff_mem.mpr member)
  have onCut := sub.filter chosen.contains
  rw [onChosen] at onCut
  have fit := (unique.filter chosen.contains).length_le_of_subset
    (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
  exact (onCut.eq_of_length_le fit).symm

def forceEdges (keys : List Requirement) (r : Requirement) : Edges :=
  if r.1 then [(flag keys r,flag keys r)] else r.2.map fun z => (original z,flag keys r)

def obligations (keys : List Requirement) : Edges := keys.flatMap (forceEdges keys)

theorem obligations_force {keys : List Requirement} {r : Requirement} {picked cut : List Nat}
    (registered : r ∈ keys) (portsAvailable : r.2 ⊆ cut)
    (satisfied : edgeCover (obligations keys) picked.toFinset)
    (required : needed (selected cut picked) r = true) :
    flag keys r ∈ picked := by
  have accepts (e : Nat × Nat) (member : e ∈ forceEdges keys r) : e.1 ∈ picked ∨ e.2 ∈ picked :=
    (satisfied e (List.mem_flatMap.mpr ⟨r,registered,member⟩)).imp List.mem_toFinset.mp List.mem_toFinset.mp
  cases constant : r.1 with
  | true =>
    have check := accepts (flag keys r,flag keys r) (by simp [forceEdges,constant])
    exact check.elim id id
  | false =>
    have witnessed : r.2.any (fun x => !(selected cut picked).contains x) = true := by
      simpa [needed,constant] using required
    obtain ⟨x,hx,absent⟩ := List.any_eq_true.mp witnessed
    have missing : original x ∉ picked := by
      intro h
      have on : x ∈ selected cut picked :=
        List.mem_filter.mpr ⟨portsAvailable hx,List.contains_iff_mem.mpr h⟩
      simp [on] at absent
    exact (accepts (original x,flag keys r)
      (by simpa [forceEdges,constant] using List.mem_map_of_mem (f := fun z => (original z,flag keys r)) hx)).resolve_left missing

theorem obligations_extend (keys : List Requirement) (chosen : List Nat) :
    edgeCover (obligations keys) (extend keys chosen).toFinset := by
  intro e he
  obtain ⟨r,inside,used⟩ := List.mem_flatMap.mp he
  cases constant : r.1 with
  | true =>
    have eq : e = (flag keys r,flag keys r) := by simpa [forceEdges,constant] using used
    subst e
    exact .inr (List.mem_toFinset.mpr ((mem_extend_flag inside chosen).mpr (by simp [needed,constant])))
  | false =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (by simpa [forceEdges,constant] using used)
    by_cases chosenX : x ∈ chosen
    · exact .inl (List.mem_toFinset.mpr ((mem_extend_original keys chosen x).mpr chosenX))
    · have usedFlag : needed chosen r = true := by
        have somePort : r.2.any (fun z => !chosen.contains z) = true :=
          List.any_eq_true.mpr ⟨x,hx,by simp [chosenX]⟩
        simp only [needed,constant,somePort,Bool.false_or]
      exact .inr (List.mem_toFinset.mpr ((mem_extend_flag inside chosen).mpr usedFlag))

theorem requirement_ports (g : Edges) (cut part : List Nat) (x : Nat) :
    (requirement g cut part x).2 ⊆ cut := by
  simp only [requirement]
  split <;> rename_i h
  · exact List.nil_subset _
  · intro z hz
    by_contra outside
    exact h (List.any_eq_true.mpr ⟨z,hz,by simp [outside]⟩)

def factorFlags (g : Edges) (p : Plan) (f : Factor) : List Nat :=
  (f.1.map (fun x => flag (requirements g p) (requirement g p.1.1 f.1 x))).dedup

def demandsFrom (g : Edges) (p : Plan) (f : Factor) (picked : List Nat) : List Nat :=
  f.1.filter fun x => picked.contains (flag (requirements g p) (requirement g p.1.1 f.1 x))

def flagPrice (g : Edges) (p : Plan) (f : Factor) (picked : List Nat) : Nat :=
  readCost f.2.1 f.2.2 (demandsFrom g p f picked)

def factorTable (cap : Nat) (g : Edges) (p : Plan) (f : Factor) : Table :=
  tableOf cap (factorFlags g p f) (flagPrice g p f)

theorem factorFlags_bound (g : Edges) (p : Plan) (f : Factor) :
    (factorFlags g p f).length ≤ f.1.length :=
  (List.dedup_sublist _).length_le.trans_eq (List.length_map ..)

theorem read_factorTable {cap : Nat} {g : Edges} {p : Plan} {f : Factor} (fits : f.1.length ≤ cap)
    (picked : List Nat) : read picked (factorTable cap g p f) = flagPrice g p f picked := by
  rw [factorTable,tableOf_read ((factorFlags_bound g p f).trans fits)]
  unfold flagPrice demandsFrom
  congr 1
  apply List.filter_congr
  intro x hx
  have name : flag (requirements g p) (requirement g p.1.1 f.1 x) ∈ factorFlags g p f :=
    List.mem_dedup.mpr (List.mem_map_of_mem hx)
  apply Bool.eq_iff_iff.mpr
  simp [project,name]

theorem flagPrice_extend {g : Edges} {p : Plan} {f : Factor} (used : f ∈ p.2)
    {chosen : List Nat} (legal : chosen ⊆ p.1.1) :
    flagPrice g p f (extend (requirements g p) chosen) = factorCost g chosen f := by
  unfold flagPrice factorCost demandsFrom forced
  congr 1
  apply List.filter_congr
  intro x hx
  rw [← requirement_exact g p.1.1 f.1 chosen x legal]
  have same := mem_extend_flag (requirement_mem (g := g) used hx) chosen
  exact Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using same)

theorem flagPrice_lower {g : Edges} {p : Plan} {f : Factor} (used : f ∈ p.2)
    {picked : List Nat} (okay : edgeCover (obligations (requirements g p)) picked.toFinset) :
    factorCost g (selected p.1.1 picked) f ≤ flagPrice g p f picked := by
  unfold factorCost flagPrice
  apply readCost_mono
  intro x hx
  have contained := List.mem_filter.mp hx
  have sub : selected p.1.1 picked ⊆ p.1.1 := fun _ h => (List.mem_filter.mp h).1
  have required := (requirement_exact g p.1.1 f.1 _ x sub).trans contained.2
  have on := obligations_force (requirement_mem used contained.1) (requirement_ports g p.1.1 f.1 x)
    okay required
  exact List.mem_filter.mpr ⟨contained.1,List.contains_iff_mem.mpr on⟩

def wire (g : Edges) (cut : List Nat) (keys : List Requirement) (f : Factor) : Edges :=
  f.1.map fun x => (x,flag keys (requirement g cut f.1 x))

def wireScope (w : Edges) : List Nat := (w.map Prod.snd).dedup

def wireDemand (w : Edges) (picked : List Nat) : List Nat :=
  (w.filter fun link => picked.contains link.2).map Prod.fst

def wiredTable (cap : Nat) (w : Edges) (cached : CoverPlateau.CostRows × Nat) : Table :=
  tableOf cap (wireScope w) (fun picked => readCost cached.1 cached.2 (wireDemand w picked))

theorem wiredTable_agrees (cap : Nat) (g : Edges) (p : Plan) (f : Factor) :
    wiredTable cap (wire g p.1.1 (requirements g p) f) f.2 = factorTable cap g p f := by
  have scope : wireScope (wire g p.1.1 (requirements g p) f) = factorFlags g p f := by
    simp only [wireScope,wire,factorFlags,List.map_map,Function.comp_def]
  have demand (picked : List Nat) : wireDemand (wire g p.1.1 (requirements g p) f) picked =
      demandsFrom g p f picked := by
    let name (x : Nat) := flag (requirements g p) (requirement g p.1.1 f.1 x)
    change (((f.1.map fun x => (x,name x)).filter fun link => picked.contains link.2).map Prod.fst) =
      f.1.filter (fun x => picked.contains (name x))
    generalize f.1 = xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      cases test : picked.contains (name x) <;>
        simp only [List.map_cons,List.filter_cons,test,Bool.false_eq_true,ite_false,ite_true,ih]
  unfold wiredTable factorTable flagPrice
  rw [scope]
  exact congrArg (tableOf cap (factorFlags g p f)) (funext (fun picked => by rw [demand]))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand
