import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominance
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionMatching

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance.Checkpoint

open Merge (Edges Arc Walk)
open SignedSharing (Triple Form)

set_option maxHeartbeats 1500000

private def v (i k : Nat) : Nat := 5*i+2+k

private def prefixes (i : Nat) : Triple := (v i 0,v i 1,v i 2)
private def waitLeft (i : Nat) : Triple := (v i 3,v i 0,v i 1)
private def waitRight (i : Nat) : Triple := (v i 4,v i 0,v i 2)

private def headClause (i : Nat) : Clause := ((v i 0,v i 1),(v i 0,v i 2))
private def tailLeft (i : Nat) : Clause := ((v i 0,v i 3),(v i 1,v i 3))
private def tailRight (i : Nat) : Clause := ((v i 0,v i 4),(v i 2,v i 4))

def front (n : Nat) : Clauses := (List.finRange n).map fun (i : Fin n) => headClause i
def back (n : Nat) : Clauses := (List.finRange n).flatMap fun (i : Fin n) => [tailLeft i,tailRight i]
def input (n : Nat) : Query :=
  (((List.finRange n).map fun (i : Fin n) => prefixes i) ++
    ((List.finRange n).flatMap fun (i : Fin n) => [waitLeft i,waitRight i]),0,1)

theorem input_row_count (n : Nat) : (input n).1.length = 3*n := by
  simp [input,List.length_flatMap]
  omega

private theorem sorted_at (i a b : Nat) :
    edge (v i a) (v i b) = (v i (min a b),v i (max a b)) := by
  rcases Nat.le_total a b with first | second
  · have move : v i a ≤ v i b := by simp [v,first]
    simp [edge,min_eq_left first,max_eq_right first,min_eq_left move,max_eq_right move]
  · have move : v i b ≤ v i a := by simp [v,second]
    simp [edge,min_eq_right second,max_eq_left second,min_eq_right move,max_eq_left move]

private theorem no_pin_option (i a b : Nat) : edge (v i a) (v i b) ≠ edge 0 1 := by
  rw [sorted_at]
  intro same
  have first := congrArg Prod.fst same
  change v i (min a b) = 0 at first
  dsimp [v] at first
  omega

private theorem raw_row (i a b c : Nat) (ab : a ≠ b) (ac : a ≠ c) :
    alreadyTrue (0,1) (v i a,v i b,v i c) = false ∧
      options (0,1) (v i a,v i b,v i c) =
        (edge (v i a) (v i b),edge (v i a) (v i c)) := by
  have apart₁ : v i a ≠ v i b := by unfold v; omega
  have apart₂ : v i a ≠ v i c := by unfold v; omega
  simp [alreadyTrue,options,Ports.Closure.tautology,apart₁,apart₂,no_pin_option]

private theorem head_options (i : Nat) : options (0,1) (prefixes i) = headClause i := by
  simpa [prefixes,headClause,sorted_at] using (raw_row i 0 1 2 (by decide) (by decide)).2

private theorem left_options (i : Nat) : options (0,1) (waitLeft i) = tailLeft i := by
  simpa [waitLeft,tailLeft,sorted_at] using (raw_row i 3 0 1 (by decide) (by decide)).2

private theorem right_options (i : Nat) : options (0,1) (waitRight i) = tailRight i := by
  simpa [waitRight,tailRight,sorted_at] using (raw_row i 4 0 2 (by decide) (by decide)).2

private theorem row_kind {n : Nat} {r : Triple} (used : r ∈ (input n).1) :
    ∃ i : Fin n, r = prefixes i ∨ r = waitLeft i ∨ r = waitRight i := by
  rcases List.mem_append.mp used with first | other
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
    exact ⟨i,.inl rfl⟩
  · obtain ⟨i,_,position⟩ := List.mem_flatMap.mp other
    exact ⟨i,.inr (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using position)⟩

theorem input_name_bound {n : Nat} {r : Triple} (used : r ∈ (input n).1) {x : Nat}
    (name : x ∈ Pivot.rowNames r) : x < 5*n+2 := by
  obtain ⟨i,shape⟩ := row_kind used
  have bound := i.isLt
  rcases shape with rfl | rfl | rfl <;>
    simp only [prefixes,waitLeft,waitRight,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false,v] at name <;>
    omega

private theorem clause_kind {n : Nat} {c : Clause} (used : c ∈ front n ++ back n) :
    ∃ i : Fin n, c = headClause i ∨ c = tailLeft i ∨ c = tailRight i := by
  rcases List.mem_append.mp used with first | other
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
    exact ⟨i,.inl rfl⟩
  · obtain ⟨i,_,position⟩ := List.mem_flatMap.mp other
    exact ⟨i,.inr (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using position)⟩

theorem clauses_matching (n : Nat) : Matching (front n ++ back n) := by
  constructor
  · intro c used collision
    obtain ⟨i,shape⟩ := clause_kind used
    rcases shape with rfl | rfl | rfl <;>
      simp only [headClause,tailLeft,tailRight,Prod.mk.injEq,v] at collision <;> omega
  · intro a ha b hb e ea eb
    obtain ⟨i,sa⟩ := clause_kind ha
    obtain ⟨j,sb⟩ := clause_kind hb
    rcases sa with rfl | rfl | rfl <;> rcases sb with rfl | rfl | rfl <;>
      rcases ea with f | f <;> rcases eb with g | g <;>
      have eq := f.symm.trans g
    all_goals simp only [headClause,tailLeft,tailRight,Prod.mk.injEq,v] at eq ⊢
    all_goals rcases eq with ⟨left,right⟩; repeat' constructor <;> omega

theorem snapshot_exact (n : Nat) : snapshot (input n) = ((0,1),[],front n ++ back n) := by
  have all : ((input n).1.filter (fun r => !alreadyTrue (0,1) r)) = (input n).1 := by
    apply List.filter_eq_self.mpr
    intro r used
    obtain ⟨i,h⟩ := row_kind used
    have ok : alreadyTrue (0,1) r = false := by
      rcases h with rfl | rfl | rfl
      · exact (raw_row i 0 1 2 (by decide) (by decide)).1
      · exact (raw_row i 3 0 1 (by decide) (by decide)).1
      · exact (raw_row i 4 0 2 (by decide) (by decide)).1
    simp [ok]
  have clauses : obligations (input n) = front n ++ back n := by
    unfold obligations
    change (((input n).1.filter (fun r => !alreadyTrue (0,1) r)).map (options (0,1))) = _
    rw [all]
    simp [input,front,back,List.map_append,List.map_flatMap,
      head_options,left_options,right_options]
  have empty : ((front n ++ back n).filter (fun c => c.1 == c.2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c used same
    exact (clauses_matching n).1 c used (beq_iff_eq.mp same)
  change ((0,1),prepare (input n)) = _
  unfold prepare
  rw [clauses]
  simp [mandatory,empty,residual]

def live (n : Nat) : List Nat := boundary (0,1) (names (front n)) (names (back n))

private def slot (i : Nat) (b : Bool) : Link := (v i 0,if b then v i 2 else v i 1)

def chosen {n : Nat} (bits : Fin n → Bool) : Edges :=
  (List.finRange n).map fun (i : Fin n) => slot i (bits i)

private theorem selected {n : Nat} {bits : Fin n → Bool} {e : Link} :
    e ∈ chosen bits ↔ ∃ i : Fin n, slot i (bits i) = e := by
  simp only [chosen,List.mem_map,List.mem_finRange,true_and]

private theorem arc_chosen {n : Nat} {bits : Fin n → Bool} {x y : Nat} (adj : Arc (chosen bits) x y) :
    ∃ i : Fin n, (x = v i 0 ∧ y = (slot i (bits i)).2) ∨ (y = v i 0 ∧ x = (slot i (bits i)).2) := by
  rcases adj with left | right
  · obtain ⟨i,eq⟩ := selected.mp left
    exact ⟨i,.inl ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩⟩
  · obtain ⟨i,eq⟩ := selected.mp right
    exact ⟨i,.inr ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩⟩

private theorem side_between (i : Nat) (b : Bool) :
    v i 1 ≤ (slot i b).2 ∧ (slot i b).2 ≤ v i 2 := by
  cases b <;> simp [slot,v]

private theorem arc_bounds {n : Nat} {bits : Fin n → Bool} {x y : Nat} (adj : Arc (chosen bits) x y) :
    ∃ i : Fin n, (v i 0 ≤ x ∧ x ≤ v i 2) ∧ (v i 0 ≤ y ∧ y ≤ v i 2) ∧
      ((x = v i 0 ∧ y = (slot i (bits i)).2) ∨ (y = v i 0 ∧ x = (slot i (bits i)).2)) := by
  obtain ⟨i,roles⟩ := arc_chosen adj
  have limits := side_between (i : Nat) (bits i)
  refine ⟨i,?_,?_,roles⟩ <;> rcases roles with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [v] at limits ⊢ <;> omega

private theorem one_neighbor {n : Nat} {bits : Fin n → Bool} {x y z : Nat}
    (left : Arc (chosen bits) x y) (right : Arc (chosen bits) x z) : y = z := by
  obtain ⟨i,xi,_,ir⟩ := arc_bounds left
  obtain ⟨j,xj,_,jr⟩ := arc_bounds right
  have same : i = j := by
    apply Fin.ext
    dsimp [v] at xi xj
    omega
  subst j
  have side := (side_between (i : Nat) (bits i)).1
  rcases ir with ⟨ix,iy⟩ | ⟨iy,ix⟩ <;> rcases jr with ⟨jx,jz⟩ | ⟨jz,jx⟩
  · exact iy.trans jz.symm
  · dsimp [v] at ix jx side
    omega
  · dsimp [v] at ix jx side
    omega
  · exact iy.trans jz.symm

private theorem walks_only_one {n : Nat} (bits : Fin n → Bool) {x y : Nat}
    (walk : Walk (chosen bits) x y) : x = y ∨ Arc (chosen bits) x y := by
  induction walk with
  | refl => exact .inl rfl
  | tail _ near ih =>
    rcases ih with rfl | before
    · exact .inr near
    · exact .inl (one_neighbor before.symm near)

theorem chosen_separated {n : Nat} (bits : Fin n → Bool) : ¬ Walk (chosen bits) 0 1 := by
  intro walk
  rcases walks_only_one bits walk with eq | adj
  · omega
  · obtain ⟨i,bound,_,_⟩ := arc_bounds adj
    dsimp [v] at bound
    omega

theorem chosen_legal {n : Nat} (bits : Fin n → Bool) : Selects (front n) (chosen bits) := by
  have build (xs : List (Fin n)) :
      Selects (xs.map fun (i : Fin n) => headClause i) (xs.map fun (i : Fin n) => slot i (bits i)) := by
    induction xs with
    | nil => exact .done
    | cons i tail ih =>
      apply Selects.push _ ih
      cases bit : bits i <;> simp [headClause,slot,bit]
  exact build (List.finRange n)

theorem chosen_complete {n : Nat} {es : Edges} (selects : Selects (front n) es) :
    ∃ bits : Fin n → Bool, chosen bits = es := by
  have reconstruct (ids : List (Fin n)) (distinct : ids.Nodup) (es : Edges)
      (s : Selects (ids.map fun (i : Fin n) => headClause i) es) :
      ∃ bits : Fin n → Bool, (ids.map fun (i : Fin n) => slot i (bits i)) = es := by
    induction ids generalizing es with
    | nil =>
      cases s
      exact ⟨fun _ => false,rfl⟩
    | cons i tail ih =>
      cases s with
      | @push _ _ e later which s =>
        obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
        obtain ⟨bits,agrees⟩ := ih nd later s
        have known : ∃ flag : Bool, slot i flag = e := by
          rcases which with eq | eq
          · exact ⟨false,eq.symm⟩
          · exact ⟨true,eq.symm⟩
        obtain ⟨flag,atHead⟩ := known
        let result := Function.update bits i flag
        have laterEq : (tail.map fun (j : Fin n) => slot j (result j)) = later := by
          rw [← agrees]
          apply List.map_congr_left
          intro j used
          have apart : j ≠ i := fun eq => fresh (eq ▸ used)
          simp [result,Function.update_of_ne apart]
        refine ⟨result,?_⟩
        simp only [List.map_cons,laterEq,result,Function.update_self,atHead]
  exact reconstruct (List.finRange n) (List.nodup_finRange n) es selects

private theorem lives_triple {n : Nat} (i : Fin n) : ∀ k ≤ 2, v i k ∈ live n := by
  intro k small
  have occurrence : headClause i ∈ front n :=
    List.mem_map_of_mem (List.mem_finRange i)
  have left : tailLeft i ∈ back n := List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp⟩
  have right : tailRight i ∈ back n := List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp⟩
  have hasFront : ∀ j ≤ 2, v i j ∈ names (front n) := by
    intro j bound
    apply List.mem_flatMap.mpr
    refine ⟨headClause i,occurrence,?_⟩
    have options : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases options with rfl | rfl | rfl <;> simp [clauseNames,endpoints,headClause]
  apply mem_boundary.mpr
  refine .inr (.inr ⟨hasFront k small,?_⟩)
  have options : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases options with rfl | rfl | rfl
  · exact List.mem_flatMap.mpr ⟨tailLeft i,left,by simp [clauseNames,endpoints,tailLeft]⟩
  · exact List.mem_flatMap.mpr ⟨tailLeft i,left,by simp [clauseNames,endpoints,tailLeft]⟩
  · exact List.mem_flatMap.mpr ⟨tailRight i,right,by simp [clauseNames,endpoints,tailRight]⟩

theorem projected_inclusion_recovers_bits {n : Nat} {a b : Fin n → Bool}
    (sub : project (live n) (chosen a) ⊆ project (live n) (chosen b)) : a = b := by
  funext i
  let x := v (i : Nat) 0
  let y := (slot (i : Nat) (a i)).2
  have known : (x,y) ∈ chosen a := selected.mpr ⟨i,rfl⟩
  have order : x < y := by
    have side := (side_between (i : Nat) (a i)).1
    dsimp [x,y,v] at *
    omega
  have xIn : x ∈ live n := lives_triple i 0 (by decide)
  have yIn : y ∈ live n := by
    unfold y slot
    cases a i
    · exact lives_triple i 1 (by decide)
    · exact lives_triple i 2 (by decide)
  have walk : Walk (chosen b) x y :=
    (project_edge.mp (sub (project_edge.mpr
      ⟨⟨xIn,yIn⟩,order,Relation.ReflTransGen.single (Or.inl known)⟩))).2.2
  rcases walks_only_one b walk with same | arc
  · exact (Nat.ne_of_lt order same).elim
  · have bNeighbor : Arc (chosen b) x (slot (i : Nat) (b i)).2 := .inl (selected.mpr ⟨i,rfl⟩)
    have values := one_neighbor arc bNeighbor
    cases ha : a i <;> cases hb : b i <;> simp [y,slot,ha,hb,v] at values ⊢

noncomputable def family (n : Nat) : List Edges :=
  ((Finset.univ : Finset (Fin n → Bool)).toList.map fun bits => project (live n) (chosen bits))

theorem family_nodup (n : Nat) : (family n).Nodup := by
  apply (Finset.nodup_toList _).map
  intro a b equality
  change project (live n) (chosen a) = project (live n) (chosen b) at equality
  exact projected_inclusion_recovers_bits (fun _ used => by rwa [← equality])

theorem family_length (n : Nat) : (family n).length = 2^n := by
  simp [family]

theorem family_every_member (n : Nat) {g : Edges} (used : g ∈ family n) :
    ∃ es, Selects (front n) es ∧ ¬ Walk es 0 1 ∧ g = project (live n) es := by
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp used
  exact ⟨chosen bits,chosen_legal bits,chosen_separated bits,rfl⟩

theorem family_contains_every_selection {n : Nat} {es : Edges} (selects : Selects (front n) es) :
    project (live n) es ∈ family n := by
  obtain ⟨bits,rfl⟩ := chosen_complete selects
  exact List.mem_map_of_mem (by simp)

theorem family_incomparable (n : Nat) {g h : Edges} (a : g ∈ family n) (b : h ∈ family n) (sub : g ⊆ h) : g = h := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp b
  rw [projected_inclusion_recovers_bits sub]

theorem family_retained (n : Nat) : minimal (family n) = family n := by
  apply List.filter_eq_self.mpr
  intro g used
  have keep : g ∈ minimal (family n) := by
    apply mem_minimal.mpr
    refine ⟨used,fun h earlier bad => ?_⟩
    obtain ⟨sub,different⟩ := strictlyBelow_exact.mp bad
    have same := family_incomparable n earlier used sub
    exact different (same ▸ List.Subset.refl _)
  exact (List.mem_filter.mp keep).2

theorem representatives_lower {n : Nat} {reps : List Edges} (reachable : reps ⊆ family n)
    (covers : ∀ g ∈ family n, ∃ h ∈ reps, h ⊆ g) : 2^n ≤ reps.length := by
  rw [← family_length n]
  apply (family_nodup n).length_le_of_subset
  intro g hg
  obtain ⟨h,haveH,sub⟩ := covers g hg
  exact (family_incomparable n (reachable haveH) hg sub) ▸ haveH

def block (i : Nat) : Clause × Clause × Clause := (headClause i,tailLeft i,tailRight i)

def blockClauses (i : Nat) : Clauses := [(block i).1,(block i).2.1,(block i).2.2]

private def rawBlock (i : Nat) : Form := [prefixes i,waitLeft i,waitRight i]

def groupedInput (n : Nat) : Query := ((List.range n).flatMap rawBlock,0,1)

def groupedClauses (n : Nat) : Clauses := (List.range n).flatMap blockClauses

private theorem group_perm {α β : Type} (xs : List α) (a b c : α → β) :
    (xs.flatMap fun i => [a i,b i,c i]).Perm
      (xs.map a ++ xs.flatMap fun i => [b i,c i]) := by
  induction xs with
  | nil => exact .refl _
  | cons i tail ih =>
    simp only [List.flatMap_cons,List.map_cons,List.cons_append]
    apply List.Perm.cons
    refine (List.Perm.append_left [b i,c i] ih).trans ?_
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      (List.Perm.append_right (tail.flatMap fun j => [b j,c j])
        (List.perm_append_comm (l₁ := [b i,c i]) (l₂ := tail.map a)))

theorem grouped_perm (n : Nat) : (groupedInput n).1.Perm (input n).1 := by
  unfold groupedInput input
  change ((List.range n).flatMap rawBlock).Perm _
  rw [← List.map_coe_finRange_eq_range,List.flatMap_map]
  exact group_perm (List.finRange n) (fun i => prefixes i) (fun i => waitLeft i) (fun i => waitRight i)

theorem grouped_clauses_perm (n : Nat) : (groupedClauses n).Perm (front n ++ back n) := by
  unfold groupedClauses blockClauses block front back
  rw [← List.map_coe_finRange_eq_range,List.flatMap_map]
  exact group_perm (List.finRange n) (fun i => headClause i) (fun i => tailLeft i) (fun i => tailRight i)

theorem grouped_snapshot (n : Nat) : snapshot (groupedInput n) = ((0,1),[],groupedClauses n) := by
  have live : ((groupedInput n).1.filter fun r => !alreadyTrue (0,1) r) = (groupedInput n).1 := by
    apply List.filter_eq_self.mpr
    intro r used
    obtain ⟨i,which⟩ := row_kind ((grouped_perm n).subset used)
    have ok : alreadyTrue (0,1) r = false := by
      rcases which with rfl | rfl | rfl
      · exact (raw_row i 0 1 2 (by decide) (by decide)).1
      · exact (raw_row i 3 0 1 (by decide) (by decide)).1
      · exact (raw_row i 4 0 2 (by decide) (by decide)).1
    simp [ok]
  have placed : obligations (groupedInput n) = groupedClauses n := by
    unfold obligations
    change ((groupedInput n).1.filter (fun r => !alreadyTrue (0,1) r)).map (options (0,1)) = _
    rw [live]
    simp [groupedInput,groupedClauses,rawBlock,List.map_flatMap,
      head_options,left_options,right_options]
    rfl
  have empty : ((groupedClauses n).filter (fun c => c.1 == c.2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c used same
    exact (clauses_matching n).1 c ((grouped_clauses_perm n).subset used) (beq_iff_eq.mp same)
  change ((0,1),prepare (groupedInput n)) = _
  unfold prepare
  rw [placed]
  simp [mandatory,empty,residual]

theorem block_name_bounds {i x : Nat} (used : x ∈ names (blockClauses i)) :
    5*i+2 ≤ x ∧ x < 5*(i+1)+2 := by
  simp only [blockClauses,block,names,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.mem_append,clauseNames,endpoints,List.mem_cons,List.not_mem_nil,or_false,
    headClause,tailLeft,tailRight,v] at used
  omega

theorem grouped_pinned (n : Nat) : Pinned (groupedInput n) := by
  refine ⟨fun x => x == 0,?_,rfl,rfl⟩
  intro r used
  obtain ⟨i,which⟩ := row_kind ((grouped_perm n).subset used)
  have zero (j : Nat) : (v i j == 0) = false := beq_eq_false_iff_ne.mpr (by unfold v; omega)
  rcases which with rfl | rfl | rfl <;> exact .inl (by simp [prefixes,waitLeft,waitRight,zero])

theorem grouped_pinned_iff (n : Nat) : Pinned (groupedInput n) ↔ Pinned (input n) := by
  constructor
  · rintro ⟨a,good,hi,lo⟩
    exact ⟨a,fun r used => good r ((grouped_perm n).symm.subset used),hi,lo⟩
  · rintro ⟨a,good,hi,lo⟩
    exact ⟨a,fun r used => good r ((grouped_perm n).subset used),hi,lo⟩

section
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev T := SignedSharing.encTriple
private abbrev F := SignedSharing.encForm
private abbrev P := encPair N N
private abbrev Q := encPair F P

private theorem v_poly (k : Nat) : ComputableInPolyTime (fun i => v i k) N N :=
  binary_add' (binary_add' (binary_mul' (const 5) id') (const 2)) (const k)

private theorem prefix_poly : ComputableInPolyTime prefixes N T :=
  (v_poly 0).prod ((v_poly 1).prod (v_poly 2))

private theorem left_poly : ComputableInPolyTime waitLeft N T :=
  (v_poly 3).prod ((v_poly 0).prod (v_poly 1))

private theorem right_poly : ComputableInPolyTime waitRight N T :=
  (v_poly 4).prod ((v_poly 0).prod (v_poly 2))

private theorem indices_poly : ComputableInPolyTime List.range U (encList N) :=
  ((map unary_to_binary).comp range).of_enc_eq (fun n => by simp [Function.comp_apply])

theorem input_poly : ComputableInPolyTime input U Q := by
  have heads := (map prefix_poly).comp indices_poly
  have two : ComputableInPolyTime (fun i => [waitLeft i,waitRight i]) N F :=
    cons' left_poly (cons' right_poly (const []))
  have tails := flatMapWithInput (f := fun (_ : Nat) i => [waitLeft i,waitRight i])
    indices_poly (two.comp (snd U N))
  refine ((listAppend' heads tails).prod (const (encOut := P) (0,1))).of_enc_eq ?_
  intro n
  change Q (input n) =
    Q ((List.range n).map prefixes ++ (List.range n).flatMap (fun i => [waitLeft i,waitRight i]),0,1)
  apply congrArg Q
  unfold input
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map,List.flatMap_map]
  rfl

theorem grouped_input_poly : ComputableInPolyTime groupedInput U Q := by
  have each : ComputableInPolyTime rawBlock N F :=
    cons' prefix_poly (cons' left_poly (cons' right_poly (const [])))
  have rows := flatMapWithInput (f := fun (_ : Nat) i => rawBlock i) indices_poly (each.comp (snd U N))
  exact rows.prod (const (0,1))

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance.Checkpoint
