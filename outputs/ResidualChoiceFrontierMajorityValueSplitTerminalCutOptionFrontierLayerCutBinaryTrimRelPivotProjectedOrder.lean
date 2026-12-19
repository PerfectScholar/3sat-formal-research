import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjected

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL

set_option maxHeartbeats 1800000

def Outside (removed : Finset Nat) (a b : Nat → Bool) : Prop :=
  ∀ x ∉ removed,b x = a x

def Board (f : CNF Nat) (removed : Finset Nat) (a : Nat → Bool) : Prop :=
  ∃ b, Outside removed a b ∧ f.eval b = true

theorem board_empty (f : CNF Nat) (a : Nat → Bool) : Board f ∅ a ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,agrees,model⟩
    have same : b = a := funext fun x => agrees x (by simp)
    exact same ▸ model
  · exact fun h => ⟨a,fun _ _ => rfl,h⟩

theorem board_insert (f : CNF Nat) (removed : Finset Nat) (p : Nat) (a : Nat → Bool) :
    Board f (insert p removed) a ↔ ∃ v, Board f removed (Function.update a p v) := by
  constructor
  · rintro ⟨b,agrees,model⟩
    refine ⟨b p,b,?_,model⟩
    intro x notRemoved
    by_cases same : x = p
    · subst x
      simp
    · rw [Function.update_of_ne same]
      exact agrees x (by simp [same,notRemoved])
  · rintro ⟨v,b,agrees,model⟩
    refine ⟨b,?_,model⟩
    intro x unseen
    have out : x ≠ p ∧ x ∉ removed := by simpa only [Finset.mem_insert,not_or] using unseen
    simpa only [Function.update_of_ne out.1] using agrees x out.2

noncomputable def stays (removed : Finset Nat) (t : Triple) : Bool :=
  removed.toList.all fun p => !Pivot.mentions t p

theorem stays_exact {removed : Finset Nat} {t : Triple} :
    stays removed t = true ↔ ∀ p ∈ removed,Pivot.mentions t p = false := by
  simp only [stays,List.all_eq_true,Finset.mem_toList,Bool.not_eq_true']

noncomputable def surviving (f : Form) (removed : Finset Nat) : Form := f.filter (stays removed)

theorem surviving_empty (f : Form) : surviving f ∅ = f := by simp [surviving,stays]

theorem surviving_insert (f : Form) (removed : Finset Nat) (p : Nat) :
    surviving f (insert p removed) = Pivot.erase (surviving f removed) p := by
  unfold surviving Pivot.erase
  rw [List.filter_filter]
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [stays_exact,Bool.and_eq_true,Bool.not_eq_true',Finset.mem_insert]
  constructor
  · intro all
    exact ⟨all p (.inl rfl),fun x got => all x (.inr got)⟩
  · rintro ⟨new,past⟩ x (rfl | seen)
    · exact new
    · exact past x seen

theorem surviving_subset {f : Form} {small large : Finset Nat} (h : small ⊆ large) :
    surviving f large ⊆ surviving f small := by
  intro r fresh
  obtain ⟨original,staysLarge⟩ := List.mem_filter.mp fresh
  exact List.mem_filter.mpr ⟨original,stays_exact.mpr (fun p seen => stays_exact.mp staysLarge p (h seen))⟩

theorem name_survives {f : Form} {removed : Finset Nat} {row : Triple}
    (stays : row ∈ surviving f removed) {x : Nat} (used : x ∈ Pivot.rowNames row) : x ∉ removed := by
  intro gone
  have off := stays_exact.mp (List.mem_filter.mp stays).2 x gone
  have on : Pivot.mentions row x = true := (Pivot.mentions_exact row x).mpr (by
    simpa [Pivot.rowNames,eq_comm] using used)
  rw [on] at off
  contradiction

def Ready (initial : State) (removed : Finset Nat) (p : Nat) : Prop :=
  ∀ a : Nat → Bool, (∃ v, Board initial.1 removed (Function.update a p v)) →
    ∃ v, Board initial.1 removed (Function.update a p v) ∧
      Source (Pivot.incident (surviving initial.2 removed) p) (Function.update a p v)

theorem ready_mono {initial : State} {small large : Finset Nat} {p : Nat}
    (inclusions : small ⊆ large) (good : Ready initial small p) :
    Ready initial large p := by
  intro a before
  obtain ⟨w,b,agrees,model⟩ := before
  have base : ∃ v, Board initial.1 small (Function.update b p v) :=
    ⟨b p,b,by simp [Function.update_eq_self,Outside],model⟩
  obtain ⟨v,⟨c,close,goodBoard⟩,localRows⟩ := good b base
  have same (x : Nat) (kept : x ∉ large) :
      Function.update b p v x = Function.update a p v x := by
    by_cases atP : x = p
    · subst x
      simp
    · simp only [Function.update_of_ne atP]
      simpa only [Function.update_of_ne atP] using agrees x kept
  refine ⟨v,⟨c,fun x h => (close x (fun hx => h (inclusions hx))).trans (same x h),goodBoard⟩,?_⟩
  intro row used
  obtain ⟨left,hit⟩ := List.mem_filter.mp used
  have old : row ∈ Pivot.incident (surviving initial.2 small) p :=
    List.mem_filter.mpr ⟨surviving_subset inclusions left,hit⟩
  exact (Ports.row_congr (fun x hx => same x (name_survives left hx))).mp (localRows row old)

def Represents (root : State) (removed : Finset Nat) (current : State) : Prop :=
  current.2 = surviving root.2 removed ∧
    ∀ a : Nat → Bool,current.1.eval a = true ↔ Board root.1 removed a

theorem represents_start (s : State) : Represents s ∅ s :=
  ⟨(surviving_empty _).symm,fun a => (board_empty _ a).symm⟩

theorem represents_advance {root current : State} {removed : Finset Nat}
    (repr : Represents root removed current) (p : Nat) :
    Represents root (insert p removed) (advance current p) := by
  refine ⟨?_,fun a => ?_⟩
  · exact (congrArg (fun (f : Form) => Pivot.erase f p) repr.1).trans (surviving_insert _ _ _).symm
  · rw [advance,project_exact,board_insert]
    exact exists_congr (fun v => repr.2 (Function.update a p v))

theorem represented_ready {root current : State} {removed : Finset Nat}
    (repr : Represents root removed current) (p : Nat) :
    CanErase current p ↔ Ready root removed p := by
  unfold Ready CanErase
  simp only [repr.1,repr.2]

inductive History (root : State) (keys : Finset Nat) : Finset Nat → State → Prop
  | start : History root keys ∅ root
  | choose {removed : Finset Nat} {current : State} {p : Nat}
      (prior : History root keys removed current) (listed : p ∈ keys) (fresh : p ∉ removed)
      (safe : CanErase current p) : History root keys (insert p removed) (advance current p)

theorem history_represents {root : State} {keys removed : Finset Nat} {now : State}
    (history : History root keys removed now) : Represents root removed now := by
  induction history with
  | start => exact represents_start root
  | @choose _ _ p _ _ _ _ ih => exact represents_advance ih p

theorem history_pinned_sat {root : State} {keys removed : Finset Nat} {now : State}
    (history : History root keys removed now) : Sat now ↔ Sat root := by
  induction history with
  | start => rfl
  | choose _ _ _ safe ih => exact (advance_sat safe).trans ih

def Terminal (root : State) (keys removed : Finset Nat) : Prop :=
  ∀ p ∈ keys,p ∉ removed → ¬ Ready root removed p

theorem history_inside_terminal {root : State} {keys removed closed : Finset Nat} {now : State}
    (history : History root keys removed now) (terminal : Terminal root keys closed) :
    removed ⊆ closed := by
  induction history with
  | start => exact Finset.empty_subset _
  | @choose removed now p prior listed fresh safe ih =>
    intro v added
    rcases Finset.mem_insert.mp added with same | priorMember
    · subst v
      by_contra absent
      exact terminal p listed absent (ready_mono ih ((represented_ready (history_represents prior) p).mp safe))
    · exact ih priorMember

theorem terminal_same {root left right : State} {keys one two : Finset Nat}
    (first : History root keys one left) (second : History root keys two right)
    (stopFirst : Terminal root keys one) (stopSecond : Terminal root keys two) :
    one = two ∧ left.2 = right.2 ∧ ∀ a : Nat → Bool,left.1.eval a = right.1.eval a := by
  have common := Finset.Subset.antisymm (history_inside_terminal first stopSecond)
    (history_inside_terminal second stopFirst)
  subst two
  have l := history_represents first
  have r := history_represents second
  exact ⟨rfl,l.1.trans r.1.symm,fun a => Bool.eq_iff_iff.mpr ((l.2 a).trans (r.2 a).symm)⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
