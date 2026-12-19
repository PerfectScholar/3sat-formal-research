import AmortizedBitSearch

/-! Finite search with repeated subproblems and possibly cyclic edges.
    The reachable-key bound is an analytic input to the theorem.
    The worklist uses equality on keys to expand each key at most once. -/

namespace SharedResidualSearch

open AmortizedBitSearch

variable {Q : Type} {reduce : Q → Action Q} {sat : Q → Prop}

structure Certificate (reduce : Q → Action Q) (sat : Q → Prop) (rank : Q → Nat) : Prop where
  answer : ∀ {q b}, reduce q = .answer b → (b = true ↔ sat q)
  soundEdge : ∀ {q children x}, reduce q = .branch children → x ∈ children → sat x → sat q
  witnessProgress : ∀ {q children}, reduce q = .branch children → sat q →
    ∃ x, x ∈ children ∧ sat x ∧ rank x < rank q

inductive ReachesAccept (reduce : Q → Action Q) : Q → Prop where
  | hit {q} : reduce q = .answer true → ReachesAccept reduce q
  | child {q children x} : reduce q = .branch children → x ∈ children →
    ReachesAccept reduce x → ReachesAccept reduce q

theorem reachesAcceptIff {rank : Q → Nat} (cert : Certificate reduce sat rank) (q : Q) :
    ReachesAccept reduce q ↔ sat q := by
  constructor
  · intro h
    induction h with
    | hit step => exact (cert.answer step).mp rfl
    | child step member _ ih => exact cert.soundEdge step member ih
  · have progress : ∀ n q, rank q = n → sat q → ReachesAccept reduce q := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro q eq hs
        cases step : reduce q with
        | answer b => exact .hit (by rw [step, (cert.answer step).mpr hs])
        | branch children =>
          obtain ⟨x, member, childSat, decreases⟩ := cert.witnessProgress step hs
          exact .child step member (ih (rank x) (eq ▸ decreases) x rfl childSat)
    exact progress (rank q) q rfl

def Checked (reduce : Q → Action Q) (seen : List Q) (q : Q) : Prop :=
  reduce q = .answer false ∨
    ∃ children, reduce q = .branch children ∧ children ⊆ seen

theorem closedRejects (seen : List Q) (closed : ∀ q ∈ seen, Checked reduce seen q) :
    ∀ q ∈ seen, ¬ ReachesAccept reduce q := by
  intro q member reaches
  induction reaches with
  | hit step =>
    rcases closed _ member with rejected | ⟨children, expanded, _⟩
    · simp [step] at rejected
    · simp [step] at expanded
  | child step childMember _ ih =>
    rcases closed _ member with rejected | ⟨children, expanded, covers⟩
    · simp [step] at rejected
    · rw [step] at expanded
      cases expanded
      exact ih (covers childMember)

def discover [DecidableEq Q] (done : List Q) : List Q → List Q → List Q
  | pending, [] => pending
  | pending, x :: xs =>
    if x ∈ done ++ pending then discover done pending xs
    else discover done (x :: pending) xs

theorem memDiscover [DecidableEq Q] (done pending children : List Q) (q : Q) :
    q ∈ done ++ discover done pending children ↔ q ∈ done ++ pending ∨ q ∈ children := by
  induction children generalizing pending with
  | nil => simp [discover]
  | cons x xs ih =>
    by_cases seen : x ∈ done ++ pending
    · rw [discover, if_pos seen, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (old | new)
        · exact Or.inl old
        · exact Or.inr (Or.inr new)
      · rintro (old | rfl | new)
        · exact Or.inl old
        · exact Or.inl seen
        · exact Or.inr new
    · rw [discover, if_neg seen, ih]
      simp only [List.mem_append, List.mem_cons]
      simp only [or_assoc, or_left_comm, or_comm]

theorem nodupDiscover [DecidableEq Q] (done pending children : List Q)
    (unique : (done ++ pending).Nodup) : (done ++ discover done pending children).Nodup := by
  induction children generalizing pending with
  | nil => exact unique
  | cons x xs ih =>
    by_cases seen : x ∈ done ++ pending
    · rw [discover, if_pos seen]
      exact ih pending unique
    · rw [discover, if_neg seen]
      apply ih
      simp only [List.Nodup, List.pairwise_append] at unique ⊢
      rcases unique with ⟨doneUnique, pendingUnique, disjoint⟩
      have outside : x ∉ done ∧ x ∉ pending := by
        simpa only [List.mem_append, not_or] using seen
      refine ⟨doneUnique, List.nodup_cons.mpr ⟨outside.2, pendingUnique⟩, ?_⟩
      intro y hy z hz
      rcases List.mem_cons.mp hz with rfl | tail
      · rintro rfl
        exact outside.1 hy
      · exact disjoint y hy z tail

def runLogged [DecidableEq Q] (reduce : Q → Action Q) :
    Nat → List Q → List Q → Option Bool × List Q
  | _, _, [] => (some false, [])
  | 0, _, _ :: _ => (none, [])
  | fuel + 1, done, q :: todo =>
    let result := match reduce q with
      | .answer true => (some true, [])
      | .answer false => runLogged reduce fuel (q :: done) todo
      | .branch children => runLogged reduce fuel (q :: done) (discover (q :: done) todo children)
    (result.1, q :: result.2)

def explore [DecidableEq Q] (reduce : Q → Action Q) (fuel : Nat) (done pending : List Q) :
    Option Bool := (runLogged reduce fuel done pending).1

def callTrace [DecidableEq Q] (reduce : Q → Action Q) (fuel : Nat) (done pending : List Q) :
    List Q := (runLogged reduce fuel done pending).2

private theorem lengthLeOfSubset [DecidableEq Q] {keys pool : List Q}
    (unique : keys.Nodup) (subset : keys ⊆ pool) : keys.length ≤ pool.length := by
  induction keys generalizing pool with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, restUnique⟩ := List.nodup_cons.mp unique
    have headIn : x ∈ pool := subset (by simp)
    have restIn : xs ⊆ pool.erase x := by
      intro y hy
      have differs : y ≠ x := fun same => fresh (same ▸ hy)
      exact (List.mem_erase_of_ne differs).mpr (subset (List.mem_cons_of_mem x hy))
    have bound := ih restUnique restIn
    rw [List.length_erase_of_mem headIn] at bound
    have positive : 0 < pool.length := List.length_pos_of_mem headIn
    simp only [List.length_cons]
    omega

private theorem memMoveToDone (done : List Q) (q : Q) (todo : List Q) (x : Q) :
    x ∈ (q :: done) ++ todo ↔ x ∈ done ++ q :: todo := by
  simp only [List.mem_append, List.mem_cons, or_assoc, or_left_comm, or_comm]

private theorem nodupMoveToDone (done : List Q) (q : Q) (todo : List Q)
    (unique : (done ++ q :: todo).Nodup) : ((q :: done) ++ todo).Nodup := by
  simp only [List.Nodup, List.pairwise_append] at unique ⊢
  rcases unique with ⟨doneUnique, pendingUnique, disjoint⟩
  rcases List.nodup_cons.mp pendingUnique with ⟨headFresh, todoUnique⟩
  refine ⟨List.nodup_cons.mpr ⟨?_, doneUnique⟩, todoUnique, ?_⟩
  · intro headIn
    exact disjoint q headIn q (by simp) rfl
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | tail
    · rintro rfl
      exact headFresh hy
    · exact disjoint x tail y (List.mem_cons_of_mem q hy)

theorem exploreCorrect [DecidableEq Q] {root : Q} {rank : Q → Nat}
    (cert : Certificate reduce sat rank) (pool : List Q)
    (poolClosed : ∀ q ∈ pool, ∀ children, reduce q = .branch children → children ⊆ pool) :
    ∀ (fuel : Nat) (done pending : List Q),
      pool.length ≤ done.length + fuel →
      (done ++ pending).Nodup →
      done ++ pending ⊆ pool →
      root ∈ done ++ pending →
      (∀ q ∈ done ++ pending, sat q → sat root) →
      (∀ q ∈ done, Checked reduce (done ++ pending) q) →
      ∃ b, explore reduce fuel done pending = some b ∧ (b = true ↔ sat root) := by
  have finish : ∀ done : List Q, root ∈ done →
      (∀ q ∈ done, Checked reduce done q) → (false = true ↔ sat root) := by
    intro done rootIn closed
    constructor
    · intro impossible
      cases impossible
    · intro satRoot
      exact False.elim (closedRejects done closed root rootIn ((reachesAcceptIff cert root).mpr satRoot))
  intro fuel
  induction fuel with
  | zero =>
    intro done pending count unique included rootIn _ closed
    cases pending with
    | nil =>
      simp only [List.append_nil] at rootIn closed
      exact ⟨false, rfl, finish done rootIn closed⟩
    | cons q todo =>
      have bound := lengthLeOfSubset unique included
      simp only [List.length_append, List.length_cons, Nat.add_zero] at count bound
      omega
  | succ fuel ih =>
    intro done pending count unique included rootIn impliesRoot closed
    cases pending with
    | nil =>
      simp only [List.append_nil] at rootIn closed
      exact ⟨false, rfl, finish done rootIn closed⟩
    | cons q todo =>
      have moved := memMoveToDone done q todo
      have qSeen : q ∈ done ++ q :: todo := by simp
      have movedUnique := nodupMoveToDone done q todo unique
      have movedCount : pool.length ≤ (q :: done).length + fuel := by
        simp only [List.length_cons] at ⊢
        omega
      cases step : reduce q with
      | answer b =>
        cases b with
        | false =>
          have closedNext : ∀ x ∈ q :: done, Checked reduce ((q :: done) ++ todo) x := by
            intro x member
            rcases List.mem_cons.mp member with rfl | old
            · exact Or.inl step
            · rcases closed x old with reject | ⟨children, expanded, covers⟩
              · exact Or.inl reject
              · exact Or.inr ⟨children, expanded, fun _ hy => (moved _).mpr (covers hy)⟩
          simpa only [explore, runLogged, step] using
            ih (q :: done) todo movedCount movedUnique (fun _ h => included ((moved _).mp h))
              ((moved _).mpr rootIn)
              (fun x h => impliesRoot x ((moved _).mp h)) closedNext
        | true =>
          have rootSat := impliesRoot q qSeen ((cert.answer step).mp rfl)
          exact ⟨true, by simp [explore, runLogged, step], ⟨fun _ => rootSat, fun _ => rfl⟩⟩
      | branch children =>
        let pendingNext := discover (q :: done) todo children
        have nextMem (x : Q) :
            x ∈ (q :: done) ++ pendingNext ↔ x ∈ done ++ q :: todo ∨ x ∈ children :=
          (memDiscover _ _ _ _).trans (or_congr (moved x) Iff.rfl)
        have closedNext : ∀ x ∈ q :: done, Checked reduce ((q :: done) ++ pendingNext) x := by
          intro x member
          rcases List.mem_cons.mp member with rfl | old
          · exact Or.inr ⟨children, step, fun y hy => (nextMem y).mpr (Or.inr hy)⟩
          · rcases closed x old with reject | ⟨oldChildren, expanded, covers⟩
            · exact Or.inl reject
            · exact Or.inr ⟨oldChildren, expanded, fun y hy => (nextMem y).mpr (Or.inl (covers hy))⟩
        have includedNext : (q :: done) ++ pendingNext ⊆ pool := by
          intro x member
          exact ((nextMem x).mp member).elim
            (fun old => included old) (fun child => poolClosed q (included qSeen) children step child)
        have soundNext : ∀ x ∈ (q :: done) ++ pendingNext, sat x → sat root := by
          intro x member sx
          exact ((nextMem x).mp member).elim
            (fun old => impliesRoot x old sx)
            (fun child => impliesRoot q qSeen (cert.soundEdge step child sx))
        simpa only [explore, runLogged, step] using
          ih (q :: done) pendingNext movedCount (nodupDiscover _ _ _ movedUnique) includedNext
            ((nextMem root).mpr (Or.inl rootIn)) soundNext closedNext

theorem solveWithKeyBound [DecidableEq Q] {rank : Q → Nat}
    (cert : Certificate reduce sat rank) (root : Q) (pool : List Q)
    (rootIn : root ∈ pool)
    (poolClosed : ∀ q ∈ pool, ∀ children, reduce q = .branch children → children ⊆ pool)
    (bound : Nat) (enough : pool.length ≤ bound) :
    ∃ b, explore reduce bound [] [root] = some b ∧ (b = true ↔ sat root) := by
  apply exploreCorrect cert pool poolClosed bound [] [root]
  · simpa using enough
  · simp
  · simpa using rootIn
  · simp
  · intro q member satQ
    simpa using (show q = root from by simpa using member) ▸ satQ
  · simp

private theorem auditTrace [DecidableEq Q] (pool : List Q)
    (poolClosed : ∀ q ∈ pool, ∀ children, reduce q = .branch children → children ⊆ pool) :
    ∀ (fuel : Nat) (done pending : List Q), (done ++ pending).Nodup →
      done ++ pending ⊆ pool →
      let calls := callTrace reduce fuel done pending
      calls.Nodup ∧ calls ⊆ pool ∧ (∀ q ∈ calls, q ∉ done) := by
  intro fuel
  induction fuel with
  | zero =>
    intro done pending _ _
    cases pending <;> simp [callTrace, runLogged]
  | succ fuel ih =>
    intro done pending unique covered
    cases pending with
    | nil => simp [callTrace, runLogged]
    | cons q todo =>
      have qInPool : q ∈ pool := covered (by simp)
      have qFresh : q ∉ done := by
        simp only [List.Nodup, List.pairwise_append] at unique
        exact fun member => unique.2.2 q member q (by simp) rfl
      have extend (next : List Q) (nextUnique : ((q :: done) ++ next).Nodup)
          (nextCovered : (q :: done) ++ next ⊆ pool) :
          let calls := q :: callTrace reduce fuel (q :: done) next
          calls.Nodup ∧ calls ⊆ pool ∧ (∀ x ∈ calls, x ∉ done) := by
        have ⟨trUnique, trCovered, trFresh⟩ := ih (q :: done) next nextUnique nextCovered
        refine ⟨List.nodup_cons.mpr ⟨fun h => trFresh q h (by simp), trUnique⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | tail
          · exact qInPool
          · exact trCovered tail
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | tail
          · exact qFresh
          · exact fun h => trFresh x tail (List.mem_cons_of_mem q h)
      have moved := memMoveToDone done q todo
      have movedUnique := nodupMoveToDone done q todo unique
      cases step : reduce q with
      | answer b =>
        cases b with
        | false =>
          simpa only [callTrace, runLogged, step] using
            extend todo movedUnique (fun x h => covered ((moved x).mp h))
        | true => simp [callTrace, runLogged, step, qFresh, qInPool]
      | branch children =>
        let next := discover (q :: done) todo children
        have nextCovered : (q :: done) ++ next ⊆ pool := by
          intro x member
          exact ((memDiscover _ _ _ x).mp member).elim
            (fun old => covered ((moved x).mp old))
            (fun fresh => poolClosed q qInPool children step fresh)
        simpa only [callTrace, runLogged, step] using
          extend next (nodupDiscover _ _ _ movedUnique) nextCovered

theorem traceHasNoRepeatedCalls [DecidableEq Q] (root : Q) (pool : List Q)
    (rootIn : root ∈ pool)
    (poolClosed : ∀ q ∈ pool, ∀ children, reduce q = .branch children → children ⊆ pool)
    (budget : Nat) :
    let calls := callTrace reduce budget [] [root]
    calls.Nodup ∧ calls.length ≤ pool.length := by
  have ⟨unique, covered, _⟩ := auditTrace pool poolClosed budget [] [root] (by simp)
    (by simpa using rootIn)
  exact ⟨unique, lengthLeOfSubset unique covered⟩

def retarget {K : Type} (key : Q → K) : Action Q → Action K
  | .answer b => .answer b
  | .branch children => .branch (children.map key)

/-- Replacing a residual by the representative of its key is safe when the
    replacement preserves satisfiability and does not increase witness rank. -/
theorem representativeCertificate {K : Type} {rank : Q → Nat}
    (cert : Certificate reduce sat rank) (key : Q → K) (representative : K → Q)
    (sameSat : ∀ q, sat (representative (key q)) ↔ sat q)
    (rankNonincreasing : ∀ q, rank (representative (key q)) ≤ rank q) :
    Certificate (fun k => retarget key (reduce (representative k)))
      (fun k => sat (representative k)) (fun k => rank (representative k)) := by
  constructor
  · intro k b step
    cases localStep : reduce (representative k) with
    | answer answer =>
      simp [retarget, localStep] at step
      subst b
      exact cert.answer localStep
    | branch children => simp [retarget, localStep] at step
  · intro k children x step member hx
    cases localStep : reduce (representative k) with
    | answer answer => simp [retarget, localStep] at step
    | branch sourceChildren =>
      simp [retarget, localStep] at step
      subst children
      obtain ⟨q, child, rfl⟩ := List.mem_map.mp member
      exact cert.soundEdge localStep child ((sameSat q).mp hx)
  · intro k children step hx
    cases localStep : reduce (representative k) with
    | answer answer => simp [retarget, localStep] at step
    | branch sourceChildren =>
      simp [retarget, localStep] at step
      subst children
      obtain ⟨q, child, hq, decreases⟩ := cert.witnessProgress localStep hx
      exact ⟨key q, List.mem_map.mpr ⟨q, child, rfl⟩, (sameSat q).mpr hq,
        Nat.lt_of_le_of_lt (rankNonincreasing q) decreases⟩

private def selfLoop (_ : Unit) : Action Unit := .branch [()]

example : (True ↔ HasWitness (fun _ : Unit => True) [()]) ∧
    explore selfLoop 1 [] [()] = some false := by
  simp [selfLoop, explore, runLogged, discover, HasWitness]

private def twoPositive : Bool → Action Bool
  | false => .answer true
  | true => .branch [false]

example : Certificate twoPositive (fun _ => True) (fun q => if q then 1 else 0) ∧
    (∀ q, (fun _ : Bool => True) ((fun _ : Unit => true) ((fun _ : Bool => ()) q)) ↔ True) ∧
    (fun k : Unit => retarget (fun _ : Bool => ()) (twoPositive ((fun _ : Unit => true) k))) =
      selfLoop := by
  refine ⟨⟨?_, ?_, ?_⟩, fun _ => Iff.rfl, rfl⟩
  · intro q b step
    cases q <;> simp [twoPositive] at step
    simp [← step]
  · intro q children x step member satChild
    exact True.intro
  · intro q children step satParent
    cases q <;> simp [twoPositive] at step
    subst children
    exact ⟨false, by simp, True.intro, by decide⟩

private def layered : Nat × Bool → Action (Nat × Bool)
  | (0, _) => .answer false
  | (n + 1, _) => .branch [(n, false), (n, true)]

def fullBinaryTreeCalls : Nat → Nat
  | 0 => 1
  | n + 1 => 1 + 2 * fullBinaryTreeCalls n

theorem fullBinaryTreeCallsExact (n : Nat) : fullBinaryTreeCalls n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fullBinaryTreeCalls, Nat.pow_succ, ← ih]
    omega

/-- Charging both outgoing edges on each visit forces an exponential root
    budget in the layer number, even when the two descendants are shared. -/
theorem unsharedMassLowerBound (weight : Nat × Bool → Nat)
    (terminal : ∀ b, 1 ≤ weight (0, b))
    (pays : ∀ n b, 1 + weight (n, false) + weight (n, true) ≤ weight (n + 1, b))
    (n : Nat) (b : Bool) : 2 ^ (n + 1) ≤ weight (n, b) + 1 := by
  rw [← fullBinaryTreeCallsExact]
  suffices h : ∀ b, fullBinaryTreeCalls n ≤ weight (n, b) by
    exact Nat.add_le_add_right (h b) 1
  induction n with
  | zero => exact terminal
  | succ n ih =>
    intro b
    have left := ih false
    have right := ih true
    have bound := pays n b
    simp only [fullBinaryTreeCalls]
    omega

set_option maxRecDepth 10000 in
example : explore layered 41 [] [(20, false)] = some false ∧
    (callTrace layered 41 [] [(20, false)]).length = 41 ∧
    fullBinaryTreeCalls 20 = 2097151 := by decide

end SharedResidualSearch

#print axioms SharedResidualSearch.reachesAcceptIff
#print axioms SharedResidualSearch.solveWithKeyBound
#print axioms SharedResidualSearch.traceHasNoRepeatedCalls
#print axioms SharedResidualSearch.representativeCertificate
#print axioms SharedResidualSearch.unsharedMassLowerBound

