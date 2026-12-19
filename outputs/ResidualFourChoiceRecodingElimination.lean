import ResidualFourChoiceRecoding

/-! Exact elimination for the recoding compatibility tables. Each intermediate
    relation is written as a complete table before the next elimination. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

def PairClosed (R : Mode → Mode → Prop) : Prop :=
  ∀ a b c x y z, R a x → R b y → R c z → R (modeMedian a b c) (modeMedian x y z)

abbrev Cells (n : Nat) := Vector (Vector (Vector (Vector Bool 3) 3) n) n

structure Network (n : Nat) where
  permitsEmpty : Bool
  cells : Cells n

@[local simp] private theorem vector_get {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt) = f i
  rw [Vector.getElem_ofFn]

def read {n : Nat} (t : Network n) (i j : Fin n) (a b : Mode) : Bool :=
  (((t.cells.get i).get j).get a).get b

def tabulate (n : Nat) (base : Bool) (entry : Fin n → Fin n → Mode → Mode → Bool) : Network n :=
  ⟨base,Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun a => Vector.ofFn fun b => entry i j a b⟩

@[simp] theorem read_tabulate {n : Nat} (base : Bool) (entry : Fin n → Fin n → Mode → Mode → Bool)
    (i j : Fin n) (a b : Mode) : read (tabulate n base entry) i j a b = entry i j a b := by
  simp [read,tabulate]

def closed {n : Nat} (t : Network n) : Prop :=
  ∀ i j, PairClosed (fun a b => read t i j a b = true)

def valid {n : Nat} (t : Network n) (w : Fin n → Mode) : Prop :=
  t.permitsEmpty = true ∧ ∀ i j, read t i j (w i) (w j) = true

private def toward {n : Nat} (t : Network (n+1)) (a : Mode) (i : Fin n) (x : Mode) : Bool :=
  read t 0 i.succ a x && read t i.succ 0 x a

private def eligible {n : Nat} (t : Network (n+1)) (a : Mode) : Bool :=
  read t 0 0 a a && (List.finRange n).all (fun i => (List.finRange 3).any (toward t a i))

private theorem eligible_exact {n : Nat} (t : Network (n+1)) (a : Mode) :
    eligible t a = true ↔ read t 0 0 a a = true ∧ ∀ i, ∃ x, toward t a i x = true := by
  simp [eligible,List.all_eq_true,List.any_eq_true]

private theorem toward_closed {n : Nat} {t : Network (n+1)} (known : closed t) (i : Fin n) :
    PairClosed (fun a x => toward t a i x = true) := by
  intro a b c x y z h₁ h₂ h₃
  simp only [toward,Bool.and_eq_true] at *
  exact ⟨known 0 i.succ _ _ _ _ _ _ h₁.1 h₂.1 h₃.1,
    known i.succ 0 _ _ _ _ _ _ h₁.2 h₂.2 h₃.2⟩

private theorem eligible_closed {n : Nat} {t : Network (n+1)} (known : closed t) {a b c : Mode}
    (h₁ : eligible t a = true) (h₂ : eligible t b = true) (h₃ : eligible t c = true) :
    eligible t (modeMedian a b c) = true := by
  obtain ⟨d₁,e₁⟩ := (eligible_exact t a).mp h₁
  obtain ⟨d₂,e₂⟩ := (eligible_exact t b).mp h₂
  obtain ⟨d₃,e₃⟩ := (eligible_exact t c).mp h₃
  refine (eligible_exact t _).mpr ⟨known 0 0 _ _ _ _ _ _ d₁ d₂ d₃,fun i => ?_⟩
  obtain ⟨x,m₁⟩ := e₁ i
  obtain ⟨y,m₂⟩ := e₂ i
  obtain ⟨z,m₃⟩ := e₃ i
  exact ⟨modeMedian x y z,toward_closed known i _ _ _ _ _ _ m₁ m₂ m₃⟩

def eliminate {n : Nat} (t : Network (n+1)) : Network n :=
  let live := Vector.ofFn (eligible t)
  tabulate n (t.permitsEmpty && (List.finRange 3).any (fun a => live.get a)) fun i j x y =>
    read t i.succ j.succ x y && (List.finRange 3).any
      (fun a => live.get a && toward t a i x && toward t a j y)

theorem eliminate_base {n : Nat} (t : Network (n+1)) :
    (eliminate t).permitsEmpty = true ↔ t.permitsEmpty = true ∧ ∃ a, eligible t a = true := by
  simp [eliminate,tabulate,List.any_eq_true]

theorem eliminate_pair {n : Nat} (t : Network (n+1)) (i j : Fin n) (x y : Mode) :
    read (eliminate t) i j x y = true ↔ read t i.succ j.succ x y = true ∧
      ∃ a, eligible t a = true ∧ toward t a i x = true ∧ toward t a j y = true := by
  simp [eliminate,List.any_eq_true,and_assoc]

theorem eliminate_closed {n : Nat} {t : Network (n+1)} (known : closed t) : closed (eliminate t) := by
  intro i j a b c x y z h₁ h₂ h₃
  obtain ⟨r₁,p,e₁,i₁,j₁⟩ := (eliminate_pair t i j a x).mp h₁
  obtain ⟨r₂,q,e₂,i₂,j₂⟩ := (eliminate_pair t i j b y).mp h₂
  obtain ⟨r₃,r,e₃,i₃,j₃⟩ := (eliminate_pair t i j c z).mp h₃
  exact (eliminate_pair t i j _ _).mpr ⟨known i.succ j.succ _ _ _ _ _ _ r₁ r₂ r₃,
    modeMedian p q r,eligible_closed known e₁ e₂ e₃,
    toward_closed known i _ _ _ _ _ _ i₁ i₂ i₃,toward_closed known j _ _ _ _ _ _ j₁ j₂ j₃⟩

private theorem combine_pins {n : Nat} {t : Network (n+1)} (known : closed t)
    (i : Fin n) (v a b c : Mode) (h₁ : eligible t a = true) (h₂ : eligible t b = true)
    (h₃ : eligible t c = true) :
    (toward t b i v = true → toward t c i v = true → toward t (modeMedian a b c) i v = true) ∧
    (toward t a i v = true → toward t c i v = true → toward t (modeMedian a b c) i v = true) ∧
    (toward t a i v = true → toward t b i v = true → toward t (modeMedian a b c) i v = true) := by
  obtain ⟨x,m₁⟩ := ((eligible_exact t a).mp h₁).2 i
  obtain ⟨y,m₂⟩ := ((eligible_exact t b).mp h₂).2 i
  obtain ⟨z,m₃⟩ := ((eligible_exact t c).mp h₃).2 i
  have step := toward_closed known i a b c
  exact ⟨fun yes also => by simpa only [(modeMedian_repeat v x).2.2] using step x v v m₁ yes also,
    fun yes also => by simpa only [(modeMedian_repeat v y).2.1] using step v y v yes m₂ also,
    fun yes also => by simpa only [(modeMedian_repeat v z).1] using step v v z yes also m₃⟩

private theorem glue {n : Nat} {t : Network (n+1)} (known : closed t) (w : Fin n → Mode)
    (rs : List (Fin n))
    (tests : ∀ s : List (Fin n), s.length ≤ 2 → s ⊆ rs →
      ∃ a, eligible t a = true ∧ ∀ i ∈ s, toward t a i (w i) = true) :
    ∃ a, eligible t a = true ∧ ∀ i ∈ rs, toward t a i (w i) = true := by
  cases rs with
  | nil => exact tests [] (by simp) (by simp)
  | cons i rs =>
    cases rs with
    | nil => exact tests [i] (by simp) (fun _ h => h)
    | cons j rs =>
      cases rs with
      | nil => exact tests [i,j] (by simp) (fun _ h => h)
      | cons k tail =>
        have sub₁ : j :: k :: tail ⊆ i :: j :: k :: tail :=
          fun _ h => List.mem_cons_of_mem i h
        have sub₂ : i :: k :: tail ⊆ i :: j :: k :: tail := by
          intro z hz
          simp only [List.mem_cons] at *
          tauto
        have sub₃ : i :: j :: tail ⊆ i :: j :: k :: tail := by
          intro z hz
          simp only [List.mem_cons] at *
          tauto
        obtain ⟨a,h₁,ma⟩ := glue known w (j::k::tail) (fun s small sub => tests s small (fun _ hs => sub₁ (sub hs)))
        obtain ⟨b,h₂,mb⟩ := glue known w (i::k::tail) (fun s small sub => tests s small (fun _ hs => sub₂ (sub hs)))
        obtain ⟨c,h₃,mc⟩ := glue known w (i::j::tail) (fun s small sub => tests s small (fun _ hs => sub₃ (sub hs)))
        refine ⟨modeMedian a b c,eligible_closed known h₁ h₂ h₃,fun z hz => ?_⟩
        have merge := combine_pins known z (w z) a b c h₁ h₂ h₃
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | rfl | rest
        · exact merge.1 (mb _ (by simp)) (mc _ (by simp))
        · exact merge.2.1 (ma _ (by simp)) (mc _ (by simp))
        · exact merge.2.2 (ma _ (by simp)) (mb _ (by simp))
        · exact merge.2.2 (ma _ (by simp [rest])) (mb _ (by simp [rest]))
termination_by rs.length

theorem eliminate_exact {n : Nat} {t : Network (n+1)} (known : closed t) (w : Fin n → Mode) :
    valid (eliminate t) w ↔ ∃ a : Mode, valid t (Fin.cases a w) := by
  constructor
  · rintro ⟨base,pairs⟩
    obtain ⟨prior,a,yes⟩ := (eliminate_base t).mp base
    have localTests (rs : List (Fin n)) (small : rs.length ≤ 2) :
        ∃ a, eligible t a = true ∧ ∀ i ∈ rs, toward t a i (w i) = true := by
      rcases rs with _ | ⟨i, _ | ⟨j, _ | ⟨k,tail⟩⟩⟩
      · exact ⟨a,yes,by simp⟩
      · obtain ⟨_,s,possible,m,_⟩ := (eliminate_pair t i i _ _).mp (pairs i i)
        exact ⟨s,possible,by simpa using m⟩
      · obtain ⟨_,s,possible,l,r⟩ := (eliminate_pair t i j _ _).mp (pairs i j)
        refine ⟨s,possible,fun k hk => ?_⟩
        rcases (by simpa using hk : k = i ∨ k = j) with rfl | rfl <;> assumption
      · simp at small
    obtain ⟨s,ready,near⟩ := glue known w (List.finRange n) (fun rs small _ => localTests rs small)
    refine ⟨s,prior,?_⟩
    have diag := ((eligible_exact t s).mp ready).1
    have cross (i : Fin n) := near i (List.mem_finRange i)
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact diag
    · exact (Bool.and_eq_true_iff.mp (cross j)).1
    · exact (Bool.and_eq_true_iff.mp (cross i)).2
    · exact ((eliminate_pair t i j _ _).mp (pairs i j)).1
  · rintro ⟨s,base,pairs⟩
    have cross (i : Fin n) : toward t s i (w i) = true :=
      Bool.and_eq_true_iff.mpr ⟨pairs 0 i.succ,pairs i.succ 0⟩
    have possible : eligible t s = true := (eligible_exact t s).mpr ⟨pairs 0 0,fun i => ⟨w i,cross i⟩⟩
    exact ⟨(eliminate_base t).mpr ⟨base,s,possible⟩,fun i j =>
      (eliminate_pair t i j _ _).mpr ⟨pairs i.succ j.succ,s,possible,cross i,cross j⟩⟩

def decideModes : (n : Nat) → Network n → Bool
  | 0, t => t.permitsEmpty
  | n+1, t => decideModes n (eliminate t)

theorem decideModes_exact {n : Nat} {t : Network n} (known : closed t) :
    decideModes n t = true ↔ ∃ w, valid t w := by
  induction n with
  | zero =>
      exact ⟨fun yes => ⟨Fin.elim0,yes,fun i => Fin.elim0 i⟩,fun ⟨_,yes,_⟩ => yes⟩
  | succ n ih =>
      rw [decideModes,ih (eliminate_closed known)]
      constructor
      · rintro ⟨w,yes⟩
        obtain ⟨a,old⟩ := (eliminate_exact known w).mp yes
        exact ⟨Fin.cases a w,old⟩
      · rintro ⟨w,yes⟩
        have same : Fin.cases (w 0) (fun i : Fin n => w i.succ) = w := by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        exact ⟨fun i => w i.succ,(eliminate_exact known _).mpr ⟨w 0,same.symm ▸ yes⟩⟩

private def allToward {n : Nat} (t : Network (n+1)) (w : Fin n → Mode) (a : Mode) : Bool :=
  read t 0 0 a a && (List.finRange n).all (fun i => toward t a i (w i))

private theorem allToward_exact {n : Nat} {t : Network (n+1)} {w : Fin n → Mode}
    (has : valid (eliminate t) w) (a : Mode) :
    allToward t w a = true ↔ valid t (Fin.cases a w) := by
  constructor
  · intro accepts
    have base := ((eliminate_base t).mp has.1).1
    have info : read t 0 0 a a = true ∧ ∀ i, toward t a i (w i) = true := by
      simpa [allToward,List.all_eq_true] using accepts
    refine ⟨base,fun i j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact info.1
    · exact (Bool.and_eq_true_iff.mp (info.2 j)).1
    · exact (Bool.and_eq_true_iff.mp (info.2 i)).2
    · exact ((eliminate_pair t i j _ _).mp (has.2 i j)).1
  · rintro ⟨_,pairs⟩
    have neighbors (i : Fin n) : toward t a i (w i) = true :=
      Bool.and_eq_true_iff.mpr ⟨pairs 0 i.succ,pairs i.succ 0⟩
    have diag : read t 0 0 a a = true := pairs 0 0
    simp [allToward,List.all_eq_true,diag,neighbors]

def recoverModes : (n : Nat) → Network n → Option (Fin n → Mode)
  | 0, t => if t.permitsEmpty then some Fin.elim0 else none
  | n+1, t => (recoverModes n (eliminate t)).bind fun w =>
      ((List.finRange 3).find? (allToward t w)).map fun a => Fin.cases a w

theorem recoverModes_sound {n : Nat} {t : Network n} (known : closed t) {w : Fin n → Mode}
    (found : recoverModes n t = some w) : valid t w := by
  induction n with
  | zero =>
      by_cases base : t.permitsEmpty = true
      · exact ⟨base,fun i => Fin.elim0 i⟩
      · simp [recoverModes,base] at found
  | succ n ih =>
      cases rest : recoverModes n (eliminate t) with
      | none => simp [recoverModes,rest] at found
      | some u =>
          cases pivot : (List.finRange 3).find? (allToward t u) with
          | none => simp [recoverModes,rest,pivot] at found
          | some a =>
              have eq : Fin.cases a u = w := by simpa [recoverModes,rest,pivot] using found
              exact eq ▸ (allToward_exact (ih (eliminate_closed known) rest) a).mp (List.find?_some pivot)

theorem recoverModes_complete {n : Nat} {t : Network n} (known : closed t)
    (w : Fin n → Mode) (model : valid t w) : ∃ u, recoverModes n t = some u := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp [recoverModes,model.1]⟩
  | succ n ih =>
      let old := fun i : Fin n => w i.succ
      have eq : Fin.cases (w 0) old = w := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have projected := (eliminate_exact known old).mpr ⟨w 0,eq.symm ▸ model⟩
      obtain ⟨u,found⟩ := ih (eliminate_closed known) old projected
      have new := recoverModes_sound (eliminate_closed known) found
      obtain ⟨a,keeps⟩ := (eliminate_exact known u).mp new
      have works := (allToward_exact new a).mpr keeps
      cases pivot : (List.finRange 3).find? (allToward t u) with
      | none =>
          have no := List.find?_eq_none.mp pivot a (List.mem_finRange a)
          simp [works] at no
      | some b => exact ⟨Fin.cases b u,by simp [recoverModes,found,pivot]⟩

abbrev Edges (n : Nat) := Fin n → Fin n → Choice → Choice → Bool

def recodingNetwork {n : Nat} (edges : Edges n) : Network n :=
  tabulate n true (fun i j => compatibilityCheck (edges i j))

theorem recodingNetwork_closed {n : Nat} (edges : Edges n) : closed (recodingNetwork edges) := by
  intro i j a b c x y z h₁ h₂ h₃
  simp only [recodingNetwork,read_tabulate,compatibilityCheck_exact] at *
  exact compatibility_modeMedian _ h₁ h₂ h₃

def admitsRecoding {n : Nat} (edges : Edges n) : Bool := decideModes n (recodingNetwork edges)

theorem admitsRecoding_exact {n : Nat} (edges : Edges n) :
    admitsRecoding edges = true ↔
      ∃ w : Fin n → Mode, ∀ i j, Compatible (fun a b => edges i j a b = true) (w i) (w j) := by
  rw [admitsRecoding,decideModes_exact (recodingNetwork_closed edges)]
  constructor
  · rintro ⟨w,_,valid⟩
    exact ⟨w,fun i j => by simpa only [recodingNetwork,read_tabulate,compatibilityCheck_exact] using valid i j⟩
  · rintro ⟨w,valid⟩
    exact ⟨w,rfl,fun i j => by simpa only [recodingNetwork,read_tabulate,compatibilityCheck_exact] using valid i j⟩

def storedEntries (n : Nat) : Nat := 9*n*n

def eliminationEntries : Nat → Nat
  | 0 => 0
  | n+1 => eliminationEntries n + storedEntries n

theorem eliminationEntries_bound (n : Nat) : eliminationEntries n ≤ n * storedEntries n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [eliminationEntries]
      have mono : storedEntries n ≤ storedEntries (n+1) := by
        unfold storedEntries
        gcongr <;> omega
      calc
        eliminationEntries n + storedEntries n ≤ n * storedEntries n + storedEntries n :=
          Nat.add_le_add_right ih _
        _ = (n+1) * storedEntries n := by rw [Nat.add_mul,Nat.one_mul]
        _ ≤ (n+1) * storedEntries (n+1) := Nat.mul_le_mul_left _ mono

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

