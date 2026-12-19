import ResidualAffineParityBoardProjection

/-! Compile every rejected word on at most two affine coordinates to one binary clause. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Eqn Equations)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineAbsorption (State)

local notation "value" => PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear

abbrev PortPair := Nat × Nat
abbrev Wire := Nat × Eqn
abbrev Word := List (Wire × Bool)

def wires (ports : PortPair) (basis : Equations) : List Wire :=
  let left := (ports.1,basis.headD impossible)
  let right := (ports.2,basis.tail.headD impossible)
  if basis.isEmpty then [] else if basis.length = 1 then [left] else [left,right]

def words (ws : List Wire) : List Word :=
  let left := ws.headD (0,impossible)
  let right := ws.tail.headD (0,impossible)
  if ws.isEmpty then [[]] else if ws.length = 1 then [[(left,false)],[(left,true)]]
  else [[(left,false),(right,false)],[(left,false),(right,true)],
    [(left,true),(right,false)],[(left,true),(right,true)]]

def link (w : Wire) : Eqn := ⟨w.1 :: w.2.vars,false⟩

def pins (word : Word) : Equations := word.map fun p => atBit p.1.2 p.2

def deny (word : Word) : Clause Nat := word.map fun p => (p.1.1,!p.2)

def trial (s : State) (word : Word) : Option (CNF Nat) :=
  (localSolve (pins word ++ s.1,s.2)).map fun accepted => if accepted then [] else [deny word]

def collect (replies : List (Option (CNF Nat))) : Option (CNF Nat) :=
  if replies.all Option.isSome then some (replies.filterMap id).flatten else none

def summarize (s : State) (ports : PortPair) (basis : Equations) : Option State :=
  if basis.length ≤ 2 then
    let ws := wires ports basis
    (collect ((words ws).map (trial s))).map fun f => (ws.map link,f)
  else none

theorem wires_basis (ports : PortPair) {basis : Equations} (cap : basis.length ≤ 2) :
    (wires ports basis).map Prod.snd = basis := by
  rcases basis with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at cap

theorem wire_name {ports : PortPair} {basis : Equations} {w : Wire} (used : w ∈ wires ports basis) :
    w.1 = ports.1 ∨ w.1 = ports.2 := by
  unfold wires at used
  split at used
  · exact (List.not_mem_nil used).elim
  · split at used
    · obtain rfl := List.mem_singleton.mp used
      exact .inl rfl
    · exact (List.mem_pair.mp used).elim (fun h => .inl (congrArg Prod.fst h)) (fun h => .inr (congrArg Prod.fst h))

theorem wire_injective {ports : PortPair} {basis : Equations} (different : ports.1 ≠ ports.2)
    {w u : Wire} (left : w ∈ wires ports basis) (right : u ∈ wires ports basis)
    (same : w.1 = u.1) : w = u := by
  unfold wires at left right
  split at left
  · exact (List.not_mem_nil left).elim
  · rename_i nonempty
    rw [ite_eq_right nonempty] at right
    split at left
    · rename_i one
      rw [ite_eq_left one] at right
      exact (List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm
    · rename_i many
      rw [ite_eq_right many] at right
      rcases List.mem_pair.mp left with rfl | rfl <;> rcases List.mem_pair.mp right with rfl | rfl
      · rfl
      · exact (different same).elim
      · exact (different same.symm).elim
      · rfl

private theorem wires_cap (ports : PortPair) (basis : Equations) : (wires ports basis).length ≤ 2 := by
  unfold wires
  split
  · simp
  · split <;> simp

theorem words_count {ws : List Wire} (cap : ws.length ≤ 2) : (words ws).length = 2 ^ ws.length := by
  rcases ws with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at cap

private theorem word_wires {ws : List Wire} {word : Word} (cap : ws.length ≤ 2) (used : word ∈ words ws) :
    word.map Prod.fst = ws := by
  rcases ws with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · obtain rfl := List.mem_singleton.mp used
    rfl
  · rcases (List.mem_pair.mp used) with rfl | rfl <;> rfl
  · change word ∈ [[(a,false),(b,false)],[(a,false),(b,true)],[(a,true),(b,false)],[(a,true),(b,true)]] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> rfl
  · simp at cap

private theorem actual_word {ws : List Wire} (cap : ws.length ≤ 2) (a : Nat → Bool) :
    (ws.map fun w => (w,a w.1)) ∈ words ws := by
  rcases ws with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩
  · exact List.mem_cons_self
  · cases h : a u.1 <;> simp [words,h]
  · cases h : a u.1 <;> cases k : a v.1 <;> simp [words,h,k]
  · simp at cap

theorem link_exact (a : Nat → Bool) (w : Wire) : (link w).Holds a ↔ a w.1 = value w.2.vars a := by
  change a w.1 + value w.2.vars a = false ↔ _
  cases a w.1 <;> cases value w.2.vars a <;> decide

private theorem pins_exact (a : Nat → Bool) (word : Word) :
    (pins word).Holds a ↔ ∀ p ∈ word, value p.1.2.vars a = p.2 := by
  simp only [pins,AffineSystem.Holds,List.forall_mem_map]
  rfl

private theorem deny_exact_word (a : Nat → Bool) (word : Word) :
    (deny word).eval a = false ↔ ∀ p ∈ word, a p.1.1 = p.2 := by
  induction word with
  | nil => simp [deny]
  | cons p rest ih =>
    rw [deny,List.map_cons,Clause.eval_cons,Bool.or_eq_false_iff,← deny,ih]
    have b : Literal.eval a (p.1.1,!p.2) = false ↔ a p.1.1 = p.2 := by
      change (a p.1.1 == !p.2) = false ↔ a p.1.1 = p.2
      generalize a p.1.1 = x
      generalize p.2 = y
      cases x <;> cases y <;> decide
    rw [b,List.forall_mem_cons]

theorem summarize_sections {s : State} {ports : PortPair} {basis : Equations} {p : State}
    (hit : summarize s ports basis = some p) :
    basis.length ≤ 2 ∧ p.1 = (wires ports basis).map link ∧
      ((words (wires ports basis)).map (trial s)).all Option.isSome = true ∧
      p.2 = (((words (wires ports basis)).map (trial s)).filterMap id).flatten := by
  unfold summarize at hit
  split at hit
  · rename_i cap
    obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    unfold collect at found
    split at found
    · rename_i known
      exact ⟨cap,rfl,known,(Option.some.inj found).symm⟩
    · contradiction
  · contradiction

theorem summarize_exact {s : State} {ports : PortPair} {basis : Equations} {p : State}
    (hit : summarize s ports basis = some p) {a : Nat → Bool} (input : p.1.Holds a) :
    p.2.eval a = true ↔ ∃ b, s.1.Holds b ∧ s.2.eval b = true ∧
      ∀ e ∈ basis, value e.vars a = value e.vars b := by
  let ws := wires ports basis
  obtain ⟨cap,links,known,output⟩ := summarize_sections hit
  have names (w : Wire) (used : w ∈ ws) : a w.1 = value w.2.vars a :=
    (link_exact a w).mp (input _ (links.symm ▸ List.mem_map_of_mem used))
  have bounded := wires_cap ports basis
  have basisEq := wires_basis ports cap
  have modelAt (w : Word) (flag : Bool) (checked : localSolve (pins w ++ s.1,s.2) = some flag) :
      flag = true ↔ ∃ b, s.1.Holds b ∧ s.2.eval b = true ∧ (pins w).Holds b := by
    rw [local_solve_exact checked]
    simp only [Satisfiable,AffineRelativeBasis.holds_append]
    tauto
  constructor
  · intro fits
    let tag := ws.map fun w => (w,a w.1)
    have selected : tag ∈ words ws := actual_word bounded a
    have offered : trial s tag ∈ (words ws).map (trial s) := List.mem_map_of_mem selected
    obtain ⟨out,decided⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp known _ offered)
    obtain ⟨flag,checked,rfl⟩ := Option.map_eq_some_iff.mp decided
    have allowed : flag = true := by
      by_contra no
      have blocked : flag = false := Bool.eq_false_iff.mpr no
      have badMember : [deny tag] ∈ (((words ws).map (trial s)).filterMap id) := by
        apply List.mem_filterMap.mpr
        refine ⟨trial s tag,offered,?_⟩
        simpa [blocked] using decided
      have kept : deny tag ∈ p.2 := by rw [output]; exact List.mem_flatten.mpr ⟨_,badMember,List.mem_cons_self⟩
      have noModel : (deny tag).eval a = false := (deny_exact_word a tag).mpr (fun x used => by
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
        rfl)
      exact Bool.noConfusion ((CNF.eval_eq_true_iff ..).mp fits _ kept |>.symm.trans noModel)
    obtain ⟨b,base,ordinary,matchPins⟩ := (modelAt tag flag checked).mp allowed
    refine ⟨b,base,ordinary,fun e he => ?_⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (basisEq.symm ▸ he)
    exact (names w hw).symm.trans (((pins_exact b tag).mp matchPins _ (List.mem_map_of_mem hw)).symm)
  · rintro ⟨b,base,ordinary,charges⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rw [output] at used
    obtain ⟨reply,keep,here⟩ := List.mem_flatten.mp used
    obtain ⟨entry,seen,someReply⟩ := List.mem_filterMap.mp keep
    obtain ⟨word,wordSeen,rfl⟩ := List.mem_map.mp seen
    obtain ⟨flag,checked,rfl⟩ := Option.map_eq_some_iff.mp someReply
    cases flag
    · have eq : r = deny word := List.mem_singleton.mp here
      subst r
      by_contra no
      have agrees := (deny_exact_word a word).mp (Bool.eq_false_iff.mpr no)
      have hitPins : (pins word).Holds b := (pins_exact ..).mpr fun x hx => by
        have wSeen : x.1 ∈ ws := by
          change x.1 ∈ wires ports basis
          rw [← word_wires bounded wordSeen]
          exact List.mem_map_of_mem hx
        have inBasis : x.1.2 ∈ basis := basisEq ▸ List.mem_map_of_mem wSeen
        exact (charges _ inBasis).symm.trans ((names _ wSeen).symm.trans (agrees _ hx))
      exact Bool.noConfusion ((modelAt word false checked).mpr ⟨b,base,ordinary,hitPins⟩)
    · exact (List.not_mem_nil here).elim

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
