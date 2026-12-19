import ResidualAffinePhaseMaskGramAlternationImplication

/-! All links of a directed cycle jointly imply equality. Every proper
subsystem has full affine span, even among equations of unbounded width. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication.Cycle

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Path build)

set_option maxHeartbeats 1500000

def next (n i : Nat) : Nat := (i + 1) % n

def edge (n i : Nat) : Row := [(i,false),(next n i,true)]

def ring (n : Nat) : CNF Nat := (List.range n).map (edge n)

theorem edge_mem {n i : Nat} (inRange : i < n) : edge n i ∈ ring n :=
  List.mem_map_of_mem (List.mem_range.mpr inRange)

theorem edge_injective (n : Nat) : Function.Injective (edge n) := by
  intro i j h
  simpa [edge] using congrArg (List.headD · (0,false)) h

theorem ring_size (n : Nat) : (ring n).length = n := by simp [ring]

theorem ring_nodup (n : Nat) : (ring n).Nodup :=
  List.Nodup.map (edge_injective n) List.nodup_range

theorem edge_eval (n i : Nat) (a : Assignment) :
    (edge n i).eval a = true ↔ (a i = true → a (next n i) = true) := by
  cases x : a i <;> cases y : a (next n i) <;>
    simp [edge,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y]

theorem next_in_range {n i : Nat} (inRange : i < n) : next n i < n :=
  Nat.mod_lt _ (by omega)

theorem next_nowrap {n i : Nat} (before : i + 1 < n) : next n i = i + 1 :=
  Nat.mod_eq_of_lt before

theorem next_wrap {n i : Nat} (last : i + 1 = n) : next n i = 0 := by
  simp [next,last]

theorem ring_arc {n i : Nat} (inRange : i < n) :
    (ring n).Implies (i,true) (next n i,true) := by
  refine ⟨edge n i,edge_mem inRange,?_,?_,?_⟩ <;> simp [edge,Std.Sat.Literal.negate]

theorem forward {n i j : Nat} (order : i ≤ j) (range : j < n) :
    Path (ring n) (i,true) (j,true) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact .refl
  | succ j ih =>
    by_cases same : i = j+1
    · subst i
      exact .refl
    · have prior := ih (by omega) (by omega)
      have arc := ring_arc (n := n) (i := j) (by omega)
      rw [next_nowrap range] at arc
      exact prior.tail arc

theorem all_reach {n i j : Nat} (left : i < n) (right : j < n) :
    Path (ring n) (i,true) (j,true) := by
  by_cases order : i ≤ j
  · exact forward order right
  · have toLast := forward (n := n) (i := i) (j := n-1) (by omega) (by omega)
    have wrap := ring_arc (n := n) (i := n-1) (by omega)
    rw [next_wrap (by omega : n - 1 + 1 = n)] at wrap
    exact (toLast.tail wrap).trans (forward (by omega) right)

theorem ring_names {n v : Nat} : v ∈ (ring n).distinctVars ↔ v < n := by
  rw [CNF.mem_distinctVars]
  refine ⟨fun h => ?_,fun h => CNF.mem_vars.mpr ⟨edge n v,edge_mem h,false,by simp [edge]⟩⟩
  obtain ⟨r,used,b,lit⟩ := CNF.mem_vars.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  have inRange := List.mem_range.mp hi
  have names : v = i ∨ v = next n i := by
    simpa [edge,Prod.mk.injEq] using
      ((List.mem_cons.mp lit).elim (fun h => Or.inl (congrArg Prod.fst h)) fun h =>
        Or.inr (congrArg Prod.fst (List.mem_singleton.mp h)))
  exact names.elim (fun h => h ▸ inRange) (fun h => h ▸ next_in_range inRange)

theorem binary_ring (n : Nat) : binary (ring n) = ring n := by
  apply List.filter_eq_self.mpr
  intro c mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem ring_constant {n : Nat} {a : Assignment}
    (same : ∀ i < n, ∀ j < n, a i = a j) : (ring n).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  have inRange := List.mem_range.mp hi
  exact (edge_eval n i a).mpr fun yes => (same i inRange _ (next_in_range inRange)).symm.trans yes

private theorem path_subset {f g : CNF Nat} (included : f ⊆ g) {l r : Literal Nat}
    (reached : Path f l r) : Path g l r := by
  induction reached with
  | refl => exact .refl
  | tail _ arc ih =>
    obtain ⟨row,used,leftLit,rightLit,rest⟩ := arc
    exact ih.tail ⟨row,included used,leftLit,rightLit,rest⟩

theorem learned_ring_perm_exact {n : Nat} (pos : 0 < n) {cs : CNF Nat}
    (perm : cs.Perm (ring n)) (a : Assignment) : (learn cs).Holds a ↔ cs.eval a = true := by
  refine ⟨fun on => ?_,learn_sound⟩
  have sameEval (model : (ring n).eval a = true) : cs.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun c used =>
      (CNF.eval_eq_true_iff ..).mp model c (perm.mem_iff.mp used)
  have allWidth : ∀ r ∈ cs, r.length ≤ 2 := by
    intro r used
    have other := perm.mem_iff.mp used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp other
    simp [edge]
  have unchanged : binary cs = cs :=
    List.filter_eq_self.mpr fun r used => decide_eq_true_eq.mpr (allWidth r used)
  have names {i : Nat} : i ∈ cs.distinctVars ↔ i < n := by
    rw [← ring_names, CNF.mem_distinctVars,CNF.mem_distinctVars]
    constructor
    · rintro h
      obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp h
      exact CNF.mem_vars.mpr ⟨r,perm.mem_iff.mp hr,b,hb⟩
    · rintro h
      obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp h
      exact CNF.mem_vars.mpr ⟨r,perm.mem_iff.mpr hr,b,hb⟩
  let ns := cs.distinctVars
  have nonempty : ns ≠ [] := fun empty => by
    have zero : 0 ∈ ns := names.mpr pos
    simp [empty] at zero
  obtain ⟨root,rest,hroot⟩ := List.exists_cons_of_ne_nil nonempty
  have hr : root < n := names.mp (show root ∈ ns by simp [hroot])
  have noConflict : (build cs).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro conflict
    have constant : (ring n).eval (fun _ => false) = true := ring_constant (fun _ _ _ _ => rfl)
    have live : cs.eval (fun _ => false) = true :=
      (CNF.eval_eq_true_iff ..).mpr fun c used =>
        (CNF.eval_eq_true_iff ..).mp constant c (perm.mem_iff.mp used)
    exact (GuardImplicationTable.conflict_exact allWidth).mp conflict ⟨fun _ => false,live⟩
  have reach {i j : Nat} (hi : i < n) (hj : j < n) : Path cs (i,true) (j,true) :=
    path_subset (fun _ h => perm.mem_iff.mpr h) (all_reach hi hj)
  have attached (i : Nat) (hi : i < n) : a i = a root := by
    have paths : roundTrip (build cs) i root true = true :=
      mutual_paths.mpr ⟨reach hi hr,reach hr hi⟩
    have choice : representative (build cs) ns i = some root := by
      rw [hroot]
      simp [representative,compatible,paths]
    have occurs : selected (build cs) ns i ∈ learn cs := by
      change selected (build cs) ns i ∈ chart (build (binary cs)) (binary cs).distinctVars
      rw [unchanged]
      change _ ∈ chart (build cs) ns
      simp only [chart,noConflict,Bool.false_eq_true,ite_false]
      exact List.mem_map_of_mem (names.mpr hi)
    have row := on _ occurs
    simp only [selected,choice,Option.elim,equality,paths,Bool.not_true] at row
    cases x : a i <;> cases y : a root <;>
      simp_all [AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
  exact sameEval (ring_constant fun i hi j hj => (attached i hi).trans (attached j hj).symm)

theorem learned_ring_exact {n : Nat} (pos : 0 < n) (a : Assignment) :
    (learn (ring n)).Holds a ↔ (ring n).eval a = true :=
  learned_ring_perm_exact pos (List.Perm.refl _) a

theorem decides_ring {n : Nat} (pos : 0 < n) {cs : CNF Nat} (perm : cs.Perm (ring n)) (F : Equations) :
    ∃ b, decide (F,cs) = some b := by
  apply decides_of_implied
  intro a model
  exact (learned_ring_perm_exact pos perm a).mp ((holds_append ..).mp model).1

private def orderAfter (n cut v : Nat) : Nat := if v ≤ cut then n + v else v

private theorem order_injective {n cut i j : Nat} (left : i < n) (right : j < n)
    (same : orderAfter n cut i = orderAfter n cut j) : i = j := by
  by_cases x : i ≤ cut <;> by_cases y : j ≤ cut <;> simp [orderAfter,x,y] at same <;> omega

private theorem order_increases {n cut i : Nat} (cutRange : cut < n) (inRange : i < n)
    (openEdge : i ≠ cut) : orderAfter n cut i < orderAfter n cut (next n i) := by
  by_cases more : i+1 < n
  · rw [next_nowrap more]
    by_cases left : i ≤ cut
    · have right : i+1 ≤ cut := by omega
      simp [orderAfter,left,right]
    · have right : ¬ i+1 ≤ cut := by omega
      simp [orderAfter,left,right]
  · have last : i+1 = n := by omega
    have right : ¬ i ≤ cut := by omega
    rw [next_wrap last]
    simpa [orderAfter,right] using inRange

private def threshold (n cut start : Nat) (outside : Assignment) : Assignment :=
  fun v => if v < n then Decidable.decide (start ≤ orderAfter n cut v) else outside v

private theorem threshold_models {n cut : Nat} {cs : CNF Nat} (inRange : cut < n)
    (subset : cs ⊆ ring n) (missing : edge n cut ∉ cs) (start : Nat) (outside : Assignment) :
    cs.eval (threshold n cut start outside) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (subset hc)
  have low := List.mem_range.mp hi
  have distinct : i ≠ cut := fun same => missing (same ▸ hc)
  apply (edge_eval n i _).mpr
  have nextRange := next_in_range low
  simp only [threshold,low,nextRange,ite_true,decide_eq_true_eq]
  exact fun yes => yes.trans (order_increases inRange low distinct).le

theorem single_bit_span {n : Nat} (S : Assignment → Prop)
    (initial : ∀ a : Assignment, ∃ seed, S seed ∧ ∀ v, n ≤ v → seed v = a v)
    (step : ∀ v < n, ∃ x y, S x ∧ S y ∧ x v ≠ y v ∧ ∀ w, w ≠ v → x w = y w) :
    Spans [] S := by
  intro F contains a _
  obtain ⟨seed,hs,outer⟩ := initial a
  let fill (k : Nat) : Assignment := fun i => if i < k then a i else seed i
  have bySteps (k : Nat) (range : k ≤ n) : F.Holds (fill k) := by
    induction k with
    | zero => simpa [fill] using contains seed (by simp [AffineSystem.Holds]) hs
    | succ k ih =>
      have previous := ih (by omega)
      by_cases unchanged : a k = seed k
      · have eq : fill (k+1) = fill k := by
          funext i
          by_cases h : i = k
          · simp [fill,h,unchanged]
          · have equal : i < k+1 ↔ i < k := by omega
            simp [fill,equal]
        simpa only [eq] using previous
      · obtain ⟨x,y,hx,hy,flip,same⟩ := step k (by omega)
        have h := Support.twist_holds previous (contains x (by simp [AffineSystem.Holds]) hx)
          (contains y (by simp [AffineSystem.Holds]) hy)
        have eq : Support.twist (fill k) x y = fill (k+1) := by
          funext i
          by_cases atBit : i = k
          · subst i
            simp only [Support.twist,fill,Nat.lt_irrefl,ite_false,Nat.lt_succ_self,ite_true]
            cases b : seed k <;> cases c : a k <;> cases u : x k <;> cases v : y k <;>
              simp [b,c,u,v,Bool.add_eq_xor] at unchanged flip ⊢
          · have equal : i < k+1 ↔ i < k := by omega
            simp only [Support.twist,fill,equal,same i atBit]
            cases (if i < k then a i else seed i) <;> cases y i <;> rfl
        exact eq ▸ h
  have final : fill n = a := by
    funext i
    by_cases h : i < n
    · simp [fill,h]
    · simp [fill,h,outer i (by omega)]
  exact final ▸ bySteps n le_rfl

theorem cut_models_full_span {n cut : Nat} {cs : CNF Nat} (inRange : cut < n)
    (subset : cs ⊆ ring n) (missing : edge n cut ∉ cs) :
    Spans [] (fun a => cs.eval a = true) := by
  apply single_bit_span (n := n)
  · intro a
    exact ⟨threshold n cut 0 a,threshold_models inRange subset missing _ _,fun v out => by
      simp [threshold,show ¬ v < n by omega]⟩
  · intro v hv
    let t := orderAfter n cut v
    let x := threshold n cut t (fun _ => false)
    let y := threshold n cut (t+1) (fun _ => false)
    refine ⟨x,y,threshold_models inRange subset missing _ _,threshold_models inRange subset missing _ _,?_,?_⟩
    · simp [x,y,threshold,hv,t]
    · intro w other
      by_cases ok : w < n
      · have distinct : orderAfter n cut w ≠ t := fun e => other (order_injective ok hv e)
        have same : (t+1 ≤ orderAfter n cut w) ↔ t ≤ orderAfter n cut w := by omega
        simp [x,y,threshold,ok,same]
      · simp [x,y,threshold,ok]

theorem proper_subsystem_full_span {n : Nat} {cs : CNF Nat}
    (subset : cs ⊆ ring n) (short : cs.length < n) :
    Spans [] (fun a => cs.eval a = true) := by
  obtain ⟨cut,inRange,missing⟩ : ∃ i, i < n ∧ edge n i ∉ cs := by
    by_contra all
    push Not at all
    have sub : ring n ⊆ cs := by
      intro c used
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
      exact all i (List.mem_range.mp hi)
    have len := (ring_nodup n).length_le_of_subset sub
    rw [ring_size] at len
    omega
  exact cut_models_full_span inRange subset missing

theorem proper_affine_consequences_trivial {n : Nat} {cs : CNF Nat} {F : Equations}
    (subset : cs ⊆ ring n) (short : cs.length < n)
    (entailed : ∀ a : Assignment, cs.eval a = true → F.Holds a) :
    ∀ a : Assignment, F.Holds a :=
  fun a => proper_subsystem_full_span subset short F (fun x _ h => entailed x h) a
    (by simp [AffineSystem.Holds])

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication.Cycle
