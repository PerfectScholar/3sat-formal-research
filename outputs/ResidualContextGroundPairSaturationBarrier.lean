import ResidualContextGroundPairSaturation
import ResidualContextGroundPairDenialControls

/-! Four odd rows competing for three colours survive every pair-feedback round. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.FixedPoint.Barrier

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (Satisfiable literal_false)
open PinSummary.ExteriorScope
open PairDenial.Controls (edge)

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
attribute [local irreducible] Feedback.prepare Feedback.close Feedback.tick PairDenial.learned

def names : List Nat := List.range 12
def holes : List (List Nat) := [[0,1,2],[3,4,5],[6,7,8],[9,10,11]]
def conflicts (x y : Nat) : Bool := (x != y) && (x/3 == y/3 || x%3 == y%3)
def frame : CNF Nat := names.flatMap fun x => (names.filter (conflicts x)).map (edge x)
def gates : List AffineCertificate.Gate := [(0,1,2,true),(3,4,5,true),(6,7,8,true),(9,10,11,true)]
def board : XORSAT.System := gates.map AffineCertificate.equation
def source : Mixed := (board,frame)
def input : CNF Nat := AffineScopedImage.reify gates frame

theorem raw_decode : Raw.decode input = source := by
  apply beq_iff_eq.mp
  decide +kernel

theorem raw_width : ∀ c ∈ input,c.length ≤ 3 := by
  have check : input.all (fun c => Decidable.decide (c.length ≤ 3)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp check c hc)

private theorem frame_eq : Relaxation.binaryFrame source = frame := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem names_equiv (v : Nat) : v ∈ frame.distinctVars ↔ v ∈ names := by
  have lr : frame.distinctVars.all names.contains = true := by decide +kernel
  have rl : names.all frame.distinctVars.contains = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp lr v h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp rl v h)⟩

private theorem edge_in {x y : Nat} (hx : x ∈ names) (hy : y ∈ names) (bad : conflicts x y = true) :
    edge x y ∈ frame :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,bad⟩)⟩

private def allowed (xs : List Nat) : Bool :=
  xs.all fun x => xs.all fun y => !conflicts x y

private theorem allowed_model {xs : List Nat} (ok : allowed xs = true) : frame.eval xs.contains = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨x,_,row⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,used,rfl⟩ := List.mem_map.mp row
  obtain ⟨_,bad⟩ := List.mem_filter.mp used
  apply Bool.eq_true_of_not_eq_false
  intro no
  simp only [edge,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_false_iff,literal_false,Bool.not_false] at no
  have pass := List.all_eq_true.mp (List.all_eq_true.mp ok x (List.contains_iff_mem.mp no.1)) y
    (List.contains_iff_mem.mp no.2)
  simp [bad] at pass

private def positive (l : Literal Nat) : List Nat := if l.2 then [l.1] else []
private def pins (l m : Literal Nat) : List Nat := positive l ++ positive m
private def possible (l m : Literal Nat) : Bool :=
  allowed (pins l m) && l.eval (pins l m).contains && m.eval (pins l m).contains

private theorem pins_preserve (l m : Literal Nat) (a : Nat → Bool) (al : l.eval a = true) (am : m.eval a = true) :
    ∀ v ∈ pins l m,a v = true := by
  intro v used
  rcases List.mem_append.mp used with h | h
  · have sign : a l.1 = l.2 := beq_iff_eq.mp al
    cases bit : l.2
    · simp [positive,bit] at h
    · have same : v = l.1 := by simpa [positive,bit] using h
      rw [same,sign,bit]
  · have sign : a m.1 = m.2 := beq_iff_eq.mp am
    cases bit : m.2
    · simp [positive,bit] at h
    · have same : v = m.1 := by simpa [positive,bit] using h
      rw [same,sign,bit]

private theorem model_possible {l m : Literal Nat} (hl : l.1 ∈ names) (hm : m.1 ∈ names)
    {a : Nat → Bool} (model : frame.eval a = true) (al : l.eval a = true) (am : m.eval a = true) :
    possible l m = true := by
  have support := pins_preserve l m a al am
  have labels : pins l m ⊆ names := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · unfold positive at h
      split at h
      · exact List.mem_singleton.mp h ▸ hl
      · simp at h
    · unfold positive at h
      split at h
      · exact List.mem_singleton.mp h ▸ hm
      · simp at h
  have fits : allowed (pins l m) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro bad
    have edgeTrue := (CNF.eval_eq_true_iff ..).mp model _ (edge_in (labels hx) (labels hy) bad)
    simp [edge,Clause.eval_cons,Literal.eval,support x hx,support y hy] at edgeTrue
  have lit (k : Literal Nat) (holds : k.eval a = true) (incl : positive k ⊆ pins l m) :
      k.eval (pins l m).contains = true := by
    have live : a k.1 = k.2 := beq_iff_eq.mp holds
    apply beq_iff_eq.mpr
    cases sig : k.2
    · exact Bool.eq_false_iff.mpr fun yes => Bool.false_ne_true
        ((live.trans sig).symm.trans (support _ (List.contains_iff_mem.mp yes)))
    · exact List.contains_iff_mem.mpr (incl (by simp [positive,sig]))
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨fits,lit l al (fun _ => List.mem_append_left _)⟩,lit m am (fun _ => List.mem_append_right _)⟩

private def witness (l m : Literal Nat) : List Nat :=
  holes.map fun row =>
    (row.find? fun v => (v != l.1 || l.2) && (v != m.1 || m.2) && allowed (v :: pins l m)).getD 0

private def view (l : Literal Nat) (w : List Nat) (v : Nat) : List Nat :=
  if w.contains v then v :: positive l else positive l

private theorem witness_check :
    (GuardImplicationTable.vertices frame).all (fun l => (GuardImplicationTable.vertices frame).all (fun m =>
      if possible l m then
        let w := witness l m
        AffineRows.test board w.contains && l.eval w.contains && m.eval w.contains &&
          names.all (fun v => allowed (view l w v) && allowed (view m w v))
      else true)) = true := by decide +kernel

private theorem view_agrees (l : Literal Nat) (w : List Nat) (on : l.eval w.contains = true) (v : Nat) :
    l.eval (view l w v).contains = true ∧ (view l w v).contains v = w.contains v := by
  have pin : w.contains l.1 = l.2 := beq_iff_eq.mp on
  have every (x : Nat) (hx : x ∈ positive l) : w.contains x = true := by
    unfold positive at hx
    split at hx
    · have eq := List.mem_singleton.mp hx
      rwa [eq,pin]
    · simp at hx
  have picked (x : Nat) (hx : x ∈ view l w v) : w.contains x = true := by
    unfold view at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | other
      · assumption
      · exact every _ other
    · exact every _ hx
  constructor
  · apply beq_iff_eq.mpr
    cases sign : l.2
    · exact Bool.eq_false_iff.mpr fun bad => Bool.false_ne_true
        ((pin.trans sign).symm.trans (picked _ (List.contains_iff_mem.mp bad)))
    · apply List.contains_iff_mem.mpr
      have keep : l.1 ∈ positive l := by simp [positive,sign]
      unfold view
      split
      · exact List.mem_cons_of_mem _ keep
      · exact keep
  · cases has : w.contains v
    · exact Bool.eq_false_iff.mpr fun bad => Bool.false_ne_true
        (has.symm.trans (picked v (List.contains_iff_mem.mp bad)))
    · apply List.contains_iff_mem.mpr
      rw [view,ite_eq_left has]
      exact List.mem_cons_self

private theorem sparse_frame (v : Nat) : frame.eval (fun w => Decidable.decide (w = v)) = true := by
  have fits : allowed [v] = true := by simp [allowed,conflicts]
  have equality : ([v] : List Nat).contains = fun w => Decidable.decide (w = v) := by
    funext w
    simp
  rw [← equality]
  exact allowed_model fits

private theorem superset_frame {known : CNF Nat} (sub : known ⊆ pool source)
    (follows : ∀ a, frame.eval a = true → known.eval a = true) (a : Nat → Bool) :
    (Relaxation.binaryFrame (augment source known)).eval a = true ↔ frame.eval a = true := by
  rw [augmented_frame source sub,frame_eq,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun h => ⟨h,follows a h⟩⟩

private theorem extended_board {known : CNF Nat} (sub : known ⊆ pool source)
    (follows : ∀ a, frame.eval a = true → known.eval a = true)
    {a : Nat → Bool} (model : board.Holds a) : (Conditioned.core (augment source known)).Holds a := by
  let s := augment source known
  have width : ∀ q ∈ Relaxation.binaryFrame s,q.length ≤ 2 :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  apply (AffineRelativeBasis.holds_append ..).mpr
  constructor
  · change (board ++ AffineFrameConsequences.hull (Relaxation.binaryFrame s)).Holds a
    apply (AffineRelativeBasis.holds_append ..).mpr
    refine ⟨model,?_⟩
    intro e he
    have forced := ((AffineFrameConsequences.hull_iff width e).mp he).2.2
    have base : ∀ w, frame.eval w = true → e.Holds w := fun w h => forced w ((superset_frame sub follows w).mpr h)
    have init : (e.vars.map fun _ => false).sum = e.rhs := base _ (by decide +kernel)
    have vanishes (ns : List Nat) : (ns.map fun _ => false).sum = false := by
      induction ns with
      | nil => rfl
      | cons v ns ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
    have rhs : e.rhs = false := init.symm.trans (vanishes e.vars)
    have coeff (v : Nat) : XORSAT.coefficient e.vars v = false := by
      have bit : XORSAT.coefficient e.vars v = e.rhs := base _ (sparse_frame v)
      exact bit.trans rhs
    apply (AffineRows.canonical_eval e (List.nodup_dedup _) (fun v hv => List.mem_dedup.mpr hv) a).mp
    have zero : XORSAT.coefficient e.vars = fun _ => false := funext coeff
    simp [AffineRows.canonical,AffineEquation.Holds,zero,rhs,Bool.zero_eq_false]
  · intro e used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    change a v + (a v + 0) = false
    rw [add_zero,BooleanRing.add_self]
    rfl

private theorem scope {known : CNF Nat} (sub : known ⊆ pool source) {l : Literal Nat}
    (listed : l ∈ (Feedback.prepare (augment source known)).2.1) :
    l ∈ GuardImplicationTable.vertices frame := by
  rw [Feedback.prepare,GuardImplicationTable.vertices_mem] at listed
  rw [GuardImplicationTable.vertices_mem,← frame_eq]
  exact (augmented_names source sub).mp listed

private theorem phase_extensions {known : CNF Nat} (sub : known ⊆ pool source)
    (follows : ∀ a, frame.eval a = true → known.eval a = true) {l m : Literal Nat}
    (hl : l ∈ (Feedback.prepare (augment source known)).2.1)
    (hm : m ∈ (Feedback.prepare (augment source known)).2.1)
    {a : Nat → Bool} (base : frame.eval a = true) (al : l.eval a = true) (am : m.eval a = true) :
    let s := augment source known
    ∃ b, (Conditioned.core s).Holds b ∧
      (GuardImplicationTable.read (Feedback.prepare s).2.2 l).eval b = false ∧
      (GuardImplicationTable.read (Feedback.prepare s).2.2 m).eval b = false := by
  let s := augment source known
  have names_of (k : Literal Nat) (hk : k ∈ (Feedback.prepare s).2.1) : k.1 ∈ names := by
    exact (names_equiv _).mp (CNF.mem_distinctVars.mpr
      ((GuardImplicationTable.vertices_mem _ _).mp (scope sub hk)))
  have live := model_possible (names_of l hl) (names_of m hm) base al am
  have found := List.all_eq_true.mp (List.all_eq_true.mp witness_check l (scope sub hl)) m (scope sub hm)
  rw [live,ite_eq_left rfl] at found
  let w := witness l m
  have part := Bool.and_eq_true_iff.mp found
  obtain ⟨ts,atM⟩ := Bool.and_eq_true_iff.mp part.1
  obtain ⟨boardOK,atL⟩ := Bool.and_eq_true_iff.mp ts
  have agrees (k : Literal Nat) (hk : k ∈ (Feedback.prepare s).2.1) (on : k.eval w.contains = true)
      (views : ∀ v ∈ names,allowed (view k w v) = true) :
      (GuardImplicationTable.read (Feedback.prepare s).2.2 k).eval w.contains = false := by
    apply Bool.eq_false_iff.mpr
    intro active
    obtain ⟨v,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp active
    have bound : v.1 ∈ names := by
      rw [Feedback.read_exclusions s hk,Feedback.exclusions] at used
      obtain ⟨i,selected,rfl⟩ := List.mem_map.mp used
      exact names_of i (List.mem_filter.mp selected).1
    have a0 := allowed_model (views v.1 bound)
    have ⟨sameK,sameV⟩ := view_agrees k w on v.1
    have off := Feedback.exclusions_follow s hk ((superset_frame sub follows _).mpr a0) sameK
    exact Bool.false_ne_true (off.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨v,used,sameV.trans truth⟩))
  refine ⟨w.contains,extended_board sub follows ((AffineRows.test_exact _ _).mp boardOK),?_,?_⟩
  · exact agrees l hl atL fun v hv => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp part.2 v hv)).1
  · exact agrees m hm atM fun v hv => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp part.2 v hv)).2

private theorem unit_closure_empty {known : CNF Nat} (sub : known ⊆ pool source)
    (follows : ∀ a, frame.eval a = true → known.eval a = true) :
    let s := augment source known
    Feedback.close (Feedback.prepare s) [] = [] := by
  let s := augment source known
  have empty : Feedback.tick (Feedback.prepare s) [] [] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l found
    rcases (Feedback.learned_exact s (.inr rfl) (List.nil_subset _)).mp found with ⟨used,h | bad⟩
    · simp at h
    · have existsPhase : ∃ a, frame.eval a = true ∧ l.eval a = true := by
        rcases l with ⟨v,sign⟩
        cases sign
        · exact ⟨fun _ => false,by decide +kernel,rfl⟩
        · exact ⟨fun w => Decidable.decide (w = v),sparse_frame v,by simp [Literal.eval]⟩
      obtain ⟨a,valid,on⟩ := existsPhase
      obtain ⟨b,core,first,_⟩ := phase_extensions sub follows used used valid on on
      exact bad ⟨b,core,rfl,first⟩
  have stable (n : Nat) : (Feedback.tick (Feedback.prepare s) [])^[n] [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,empty]
  change Feedback.close (Feedback.prepare s) [] = []
  rw [Feedback.close]
  exact stable _

theorem original_frame_survives_all_rounds (n : Nat) :
    ∀ a, frame.eval a = true → (run (plan source []) n).eval a = true := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ k prev =>
    let before := run (plan source []) k
    let mixed := augment source before
    have within : before ⊆ pool source := (run_sublist (plan source []) k).subset
    have unit := unit_closure_empty (known := before) within prev
    intro b good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c seen
    rw [run,Function.iterate_succ_apply'] at seen
    change c ∈ (tick (plan source []) before) at seen
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp seen).2 with old | new
    · exact (CNF.eval_eq_true_iff ..).mp (prev b good) c (List.contains_iff_mem.mp old)
    · have hit : c ∈ PairDenial.learned (Feedback.prepare mixed) [] := List.contains_iff_mem.mp new
      obtain ⟨l,hl,m,hm,bad,rfl⟩ := PairDenial.learned_exact.mp hit
      apply Bool.eq_true_of_not_eq_false
      intro off
      obtain ⟨onL,onM⟩ := (PairDenial.denies_when_joint l m b).mp off
      obtain ⟨w,affine,first,last⟩ := phase_extensions within prev hl hm good onL onM
      exact (PairDenial.reject_exact mixed (.inr rfl) hl hm).mp bad
        ⟨w,affine,rfl,by rw [unit]; rfl,first,last⟩

theorem fixed_point_survives : refutesWith (pool source) source [] = false := by
  let known := close (plan source [])
  let s := augment source known
  have sub : known ⊆ pool source := (run_sublist (plan source []) (pool source).length).subset
  have follows : ∀ a, frame.eval a = true → known.eval a = true :=
    original_frame_survives_all_rounds _
  have unit := unit_closure_empty (known := known) sub follows
  let a (v : Nat) := v == 0 || v == 3 || v == 6 || v == 9
  have model : board.Holds a := (AffineRows.test_exact _ a).mp (by decide +kernel)
  apply (Feedback.closed_extension s (.inr rfl)).mpr
  exact ⟨a,extended_board sub follows model,rfl,by rw [unit]; rfl⟩

private theorem odd_chooses (ns : List Nat) (a : Nat → Bool)
    (odd : (⟨ns,true⟩ : AffineEquation Nat).Holds a) : ∃ v ∈ ns,a v = true := by
  by_contra no
  have all (v : Nat) (used : v ∈ ns) : a v = false := Bool.eq_false_iff.mpr fun yes => no ⟨v,used,yes⟩
  have zero (xs : List Nat) : (xs.map fun _ => false).sum = false := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
  change (ns.map a).sum = true at odd
  rw [List.map_congr_left all,zero] at odd
  contradiction

private theorem four_colours (p q r s : Fin 3) :
    p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → False := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> decide

theorem mixed_unsatisfiable : ¬ Satisfiable source := by
  rintro ⟨a,affine,base⟩
  let place (i : Nat) : List Nat := [3*i,3*i+1,3*i+2]
  have row (i : Nat) (bound : i < 4) : (⟨place i,true⟩ : AffineEquation Nat) ∈ board := by
    have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases split with rfl | rfl | rfl | rfl <;> decide +kernel
  have picked (i : Nat) (bound : i < 4) := odd_chooses (place i) a (affine _ (row i bound))
  obtain ⟨p,hp,onP⟩ := picked 0 (by decide)
  obtain ⟨q,hq,onQ⟩ := picked 1 (by decide)
  obtain ⟨r,hr,onR⟩ := picked 2 (by decide)
  obtain ⟨s,hs,onS⟩ := picked 3 (by decide)
  have apart {i j u v : Nat} (hi : i < 4) (hj : j < 4) (diff : i < j)
      (inU : u ∈ place i) (inV : v ∈ place j) (onU : a u = true) (onV : a v = true) :
      (⟨u%3,Nat.mod_lt _ (by decide)⟩ : Fin 3) ≠ ⟨v%3,Nat.mod_lt _ (by decide)⟩ := by
    intro same
    have colour : u%3 = v%3 := congrArg Fin.val same
    simp only [place,List.mem_cons,List.not_mem_nil,or_false] at inU inV
    have distinct : u ≠ v := by omega
    have hx : u ∈ names := by simp [names]; omega
    have hy : v ∈ names := by simp [names]; omega
    have inFrame : edge u v ∈ frame := edge_in hx hy (by simp [conflicts,distinct,colour])
    have passes := (CNF.eval_eq_true_iff ..).mp base _ inFrame
    simp [edge,Clause.eval_cons,Literal.eval,onU,onV] at passes
  exact four_colours _ _ _ _
    (apart (by decide) (by decide) (by decide) hp hq onP onQ)
    (apart (by decide) (by decide) (by decide) hp hr onP onR)
    (apart (by decide) (by decide) (by decide) hp hs onP onS)
    (apart (by decide) (by decide) (by decide) hq hr onQ onR)
    (apart (by decide) (by decide) (by decide) hq hs onQ onS)
    (apart (by decide) (by decide) (by decide) hr hs onR onS)

theorem raw_unsatisfiable : ¬ input.Satisfiable := by
  intro good
  exact mixed_unsatisfiable ((Raw.decode_sat input).mpr good |> fun h => raw_decode ▸ h)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.FixedPoint.Barrier
