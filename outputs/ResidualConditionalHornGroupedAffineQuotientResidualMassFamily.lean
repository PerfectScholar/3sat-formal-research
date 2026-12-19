import ResidualConditionalHornGroupedAffineQuotientRecursionFactored

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ResidualMass

open Cslib.Logic.PL Cslib.Complexity
open SemanticSupport.SignedSaturation (wideRows)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts parts_cover parts_apart Apart)

set_option maxRecDepth 19500
set_option maxHeartbeats 4700000

def wire (j : Nat) (p : Fin 3) : Nat := 3*j + p.val + 1

theorem wire_inj {i j : Nat} {p q : Fin 3} (eq : wire i p = wire j q) : i = j ∧ p = q := by
  have hp := p.isLt
  have hq := q.isLt
  unfold wire at eq
  exact ⟨by omega,Fin.ext (by omega)⟩

private theorem wire_ne_zero (j : Nat) (p : Fin 3) : wire j p ≠ 0 := by unfold wire; omega

def cube (j : Nat) : Rows := AffineCertificate.rows (wire j 0,wire j 1,wire j 2,true)
def link (j : Nat) : Row := [(0,true),(wire j 0,true)]
def linked (names : List Nat) : Rows := names.flatMap cube ++ names.map link
def focus (j : Nat) : Row := [(wire j 0,false),(wire j 1,false)]

private theorem cube_length (j : Nat) : (cube j).length = 4 := rfl

theorem cube_shape {j : Nat} {r : Row} (used : r ∈ cube j) :
    r.length = 3 ∧ r.Nodup ∧ SignedPropagationSubstitution.tautology r = false := by
  have h01 : wire j 0 ≠ wire j 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (wire_inj h).2
  have h02 : wire j 0 ≠ wire j 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (wire_inj h).2
  have h12 : wire j 1 ≠ wire j 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (wire_inj h).2
  simp only [cube,AffineCertificate.rows,Bool.not_true,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;>
    simp [SignedPropagationSubstitution.tautology,PropagationRepair.opposite,Prod.ext_iff,h01,h02,h12,
      Ne.symm h01,Ne.symm h02,Ne.symm h12]

theorem cube_name {j : Nat} {r : Row} {l : Lit} (used : r ∈ cube j) (inRow : l ∈ r) :
    ∃ t : Fin 3,l.1 = wire j t := by
  simp only [cube,AffineCertificate.rows,Bool.not_true,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inRow <;>
    rcases inRow with rfl | rfl | rfl <;>
    first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩

theorem cube_gateway {j : Nat} {r : Row} (used : r ∈ cube j) :
    ∃ bit, (wire j 0,bit) ∈ r := by
  simp only [cube,AffineCertificate.rows,Bool.not_true,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  all_goals exact ⟨_,List.mem_cons_self⟩

theorem cubes_nodup {names : List Nat} (nd : names.Nodup) : (names.flatMap cube).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro j _
    simp [cube,AffineCertificate.rows,Prod.ext_iff]
  · apply nd.imp
    intro i j apart
    apply List.disjoint_left.mpr
    intro r first second
    obtain ⟨flag,found⟩ := cube_gateway first
    obtain ⟨t,equality⟩ := cube_name second found
    exact apart (wire_inj equality).1

theorem linked_width (names : List Nat) : WidthThree (linked names) := by
  intro r used
  rcases List.mem_append.mp used with wide | small
  · obtain ⟨j,_,inside⟩ := List.mem_flatMap.mp wide
    exact (cube_shape inside).1.le
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp small
    simp [link]

theorem linked_rank (names : List Nat) : rank (linked names) = 4*names.length := by
  have cubes : wideRows (names.flatMap cube) = names.flatMap cube := List.filter_eq_self.mpr (by
    intro r used
    obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp used
    exact decide_eq_true (by rw [(cube_shape hr).1]; decide))
  have links : wideRows (names.map link) = [] := List.filter_eq_nil_iff.mpr (by
    intro r used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
    simp [link])
  unfold rank linked
  rw [show wideRows (names.flatMap cube ++ names.map link) =
      wideRows (names.flatMap cube) ++ wideRows (names.map link) from List.filter_append _ _,
      cubes,links,List.append_nil]
  simp [List.length_flatMap,cube_length,List.map_const',Nat.mul_comm]

theorem cube_heads {g : Rows} {j : Nat} (inside : cube j ⊆ g) (s t : Bool) :
    ([(wire j 0,s),(wire j 1,t)] : Row) ∈ selected g := by
  let r : Row := [(wire j 0,s),(wire j 1,t),(wire j 2,!(s ^^ t))]
  have present : r ∈ cube j := by
    cases s <;> cases t <;> simp [r,cube,AffineCertificate.rows]
  exact first_selected (inside present) rfl

theorem linked_model {names : List Nat} {a : Nat → Bool} (onHub : a 0 = true)
    (onGates : ∀ j ∈ names,(cube j).eval a = true) : (linked names).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r present
  rcases List.mem_append.mp present with inGate | inLink
  · obtain ⟨j,chosen,used⟩ := List.mem_flatMap.mp inGate
    exact (CNF.eval_eq_true_iff ..).mp (onGates j chosen) _ used
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp inLink
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,true),by simp [link],onHub⟩

def allTrue (_ : Nat) : Bool := true

theorem all_true_model (names : List Nat) : (linked names).eval allTrue = true := by
  apply linked_model rfl
  intro j _
  rw [cube,AffineCertificate.rows_equation]
  rfl

def toggled (j : Nat) (s t : Fin 3) (v : Nat) : Bool :=
  decide (v ≠ wire j s ∧ v ≠ wire j t)

private theorem toggle_at (j : Nat) (s t k : Fin 3) :
    toggled j s t (wire j k) = decide (k ≠ s ∧ k ≠ t) := by
  unfold toggled
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => ⟨fun e => h.1 (e ▸ rfl),fun e => h.2 (e ▸ rfl)⟩,
    fun h => ⟨fun e => h.1 (wire_inj e).2,fun e => h.2 (wire_inj e).2⟩⟩

private theorem toggle_off_gate {j k : Nat} (other : k ≠ j) (s t p : Fin 3) :
    toggled j s t (wire k p) = true :=
  decide_eq_true ⟨fun eq => other (wire_inj eq).1,fun eq => other (wire_inj eq).1⟩

theorem toggle_model (names : List Nat) (j : Nat) {s t : Fin 3} (different : s ≠ t) :
    (linked names).eval (toggled j s t) = true := by
  have hub : toggled j s t 0 = true := decide_eq_true
    ⟨Ne.symm (wire_ne_zero j s),Ne.symm (wire_ne_zero j t)⟩
  apply linked_model hub
  intro k _
  rw [cube,AffineCertificate.rows_equation]
  simp only [AffineCertificate.equation,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  by_cases eq : k = j
  · subst k
    rw [toggle_at,toggle_at,toggle_at]
    fin_cases s <;> fin_cases t
    all_goals first | contradiction | decide
  · rw [toggle_off_gate eq, toggle_off_gate eq, toggle_off_gate eq]
    rfl

private theorem spare (j : Nat) (s : Fin 3) (w : Nat) :
    ∃ t : Fin 3,t ≠ s ∧ wire j t ≠ w := by
  have two : ∃ p q : Fin 3,p ≠ s ∧ q ≠ s ∧ p ≠ q := by
    fin_cases s
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
    · exact ⟨0,1,by decide,by decide,by decide⟩
  obtain ⟨p,q,hp,hq,apart⟩ := two
  by_cases e : wire j p = w
  · exact ⟨q,hq,fun bad => apart (wire_inj (e.trans bad.symm)).2⟩
  · exact ⟨p,hp,e⟩

theorem focus_false_true (i : Nat) : (focus i).eval allTrue = false := rfl

theorem focus_false_toggle {i j : Nat} (other : i ≠ j) (s t : Fin 3) :
    (focus i).eval (toggled j s t) = false := by
  simp [focus,Clause.eval_cons,Clause.eval_nil,Literal.eval,toggle_off_gate other]

private theorem on_part {f g : Rows} (covers : f ⊆ g) {a : Nat → Bool} (model : g.eval a = true) :
    f.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (covers used))

structure GateModels (g : Rows) (j : Nat) : Prop where
  allTrue : g.eval ResidualMass.allTrue = true
  toggle : ∀ {s t : Fin 3}, s ≠ t → g.eval (toggled j s t) = true

theorem GateModels.of_subset {f g : Rows} {j : Nat} (models : GateModels g j) (within : f ⊆ g) :
    GateModels f j :=
  ⟨on_part within models.allTrue,fun h => on_part within (models.toggle h)⟩

theorem linked_models (names : List Nat) (j : Nat) : GateModels (linked names) j :=
  ⟨all_true_model names,fun h => toggle_model names j h⟩

theorem surviving_wire_free_of_models {g : Rows} {i j : Nat} (models : GateModels g j)
    (other : j ≠ i) (p : Fin 3) (w : Nat) (different : w ≠ wire j p) :
    ∃ a b : Nat → Bool,
      (work (AffineCertificate.extract g) (branchRows g (focus i))).Holds a ∧
      (work (AffineCertificate.extract g) (branchRows g (focus i))).Holds b ∧
      a w = b w ∧ a (wire j p) ≠ b (wire j p) := by
  obtain ⟨t,apartT,notW⟩ := spare j p w
  let b := toggled j p t
  have ma := models.allTrue
  have mb : g.eval b = true := models.toggle (Ne.symm apartT)
  have first : (work (AffineCertificate.extract g) (branchRows g (focus i))).Holds allTrue :=
    work_holds (AffineCertificate.extract_holds ma) (seeded_exact.mpr ⟨ma,focus_false_true i⟩)
  have second : (work (AffineCertificate.extract g) (branchRows g (focus i))).Holds b :=
    work_holds (AffineCertificate.extract_holds mb) (seeded_exact.mpr ⟨mb,focus_false_toggle (Ne.symm other) p t⟩)
  refine ⟨allTrue,b,first,second,?_,?_⟩
  · exact (decide_eq_true ⟨different,Ne.symm notW⟩).symm
  · have falseHere : b (wire j p) = false := decide_eq_false (fun h => h.1 rfl)
    exact fun equality => Bool.false_ne_true ((equality.trans falseHere).symm)

theorem surviving_wire_free {names : List Nat} {g : Rows} (within : g ⊆ linked names)
    {i j : Nat} (other : j ≠ i) (p : Fin 3) (w : Nat) (different : w ≠ wire j p) :
    ∃ a b : Nat → Bool,
      (work (AffineCertificate.extract g) (branchRows g (focus i))).Holds a ∧
      (work (AffineCertificate.extract g) (branchRows g (focus i))).Holds b ∧
      a w = b w ∧ a (wire j p) ≠ b (wire j p) :=
  surviving_wire_free_of_models ((linked_models names j).of_subset within) other p w different

private theorem overlapping_parts_eq {bs : Parts} (apart : Apart bs)
    {g h : Rows} (left : g ∈ bs) (right : h ∈ bs) {v : Nat}
    (inLeft : v ∈ g.vars) (inRight : v ∈ h.vars) : g = h := by
  induction bs with
  | nil => contradiction
  | cons p ps ih =>
    have sep := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp left with rfl | gIn <;> rcases List.mem_cons.mp right with rfl | hIn
    · rfl
    · exact ((List.disjoint_left.mp (sep.1 _ hIn)) inLeft inRight).elim
    · exact ((List.disjoint_left.mp (sep.1 _ gIn)) inRight inLeft).elim
    · exact ih sep.2 gIn hIn

theorem component_cover_linked {f : Rows} {names : List Nat} (included : linked names ⊆ f)
    (nonempty : names ≠ []) : ∃ g ∈ parts f,linked names ⊆ g := by
  have rowAppears {r : Row} (used : r ∈ f) : ∃ g ∈ parts f,r ∈ g :=
    List.mem_flatten.mp ((parts_cover f).mem_iff.mpr used)
  obtain ⟨j,chosen⟩ := List.exists_mem_of_ne_nil names nonempty
  have link_in {k : Nat} (listed : k ∈ names) : link k ∈ f :=
    included (List.mem_append_right _ (List.mem_map_of_mem listed))
  obtain ⟨g,part,linkRow⟩ := rowAppears (link_in chosen)
  have root : 0 ∈ g.vars := CNF.mem_vars.mpr ⟨_,linkRow,true,by simp [link]⟩
  have everyLink {k : Nat} (hk : k ∈ names) : link k ∈ g := by
    obtain ⟨other,elsewhere,bridge⟩ := rowAppears (link_in hk)
    have shared : 0 ∈ other.vars := CNF.mem_vars.mpr ⟨_,bridge,true,by simp [link]⟩
    have same := overlapping_parts_eq (parts_apart f) elsewhere part shared root
    exact same ▸ bridge
  refine ⟨g,part,?_⟩
  intro r used
  rcases List.mem_append.mp used with fromGate | fromLink
  · obtain ⟨k,hk,inGate⟩ := List.mem_flatMap.mp fromGate
    obtain ⟨other,elsewhere,seen⟩ := rowAppears (included used)
    obtain ⟨bit,onGate⟩ := cube_gateway inGate
    have xLeft : wire k 0 ∈ other.vars := CNF.mem_vars.mpr ⟨_,seen,bit,onGate⟩
    have xRight : wire k 0 ∈ g.vars := CNF.mem_vars.mpr ⟨_,everyLink hk,true,by simp [link]⟩
    have same := overlapping_parts_eq (parts_apart f) elsewhere part xLeft xRight
    exact same ▸ seen
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp fromLink
    exact everyLink hk

theorem linked_component {names : List Nat} (nonempty : names ≠ []) :
    ∃ g ∈ parts (linked names),linked names ⊆ g :=
  component_cover_linked (fun _ h => h) nonempty

#print axioms cubes_nodup
#print axioms linked_rank
#print axioms surviving_wire_free
#print axioms linked_component
#print axioms surviving_wire_free_of_models
#print axioms component_cover_linked

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ResidualMass
