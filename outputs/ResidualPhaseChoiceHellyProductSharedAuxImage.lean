import ResidualPhaseChoiceHellyProductSharedAux

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.SharedAux

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (Gate equation)
open PhaseJoin
open BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open DemandRadius (Job)

set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

private theorem greatest (x y n : Nat) (hx : x < n) (hy : y < n) :
    highest (equation (x,y,n,false)) = n := by
  change max (max x y) n = n
  exact max_eq_right (max_le hx.le hy.le)

private def Marks (gs : List Gate) (v : Nat) : Prop :=
  ∃ g ∈ gs, (equation g).rhs = false ∧ highest (equation g) = v

private theorem marks_cons (g : Gate) (gs : List Gate) (v : Nat) :
    Marks (g::gs) v ↔ ((equation g).rhs = false ∧ highest (equation g) = v) ∨ Marks gs v := by
  simp only [Marks,List.mem_cons,or_and_right,exists_or,exists_eq_left]

private theorem marks_append (gs hs : List Gate) (v : Nat) :
    Marks (gs++hs) v ↔ Marks gs v ∨ Marks hs v := by
  simp only [Marks,List.mem_append,or_and_right,exists_or]

private theorem gates_marks (vs : List Nat) (n x y : Nat)
    (hx : x < n) (hy : y < n) (bound : ∀ v ∈ vs,v < n) (v : Nat) :
    Marks (Chain.gatesFrom n x y vs) v ↔ n ≤ v ∧ v < n + (vs.length-1) := by
  induction vs generalizing n x y with
  | nil => simp [Chain.gatesFrom,Marks]
  | cons z rest ih =>
    cases rest with
    | nil => simp [Chain.gatesFrom,Marks,equation]
    | cons w ws =>
      have hz : z < n := bound z (by simp)
      have later : ∀ u ∈ w::ws,u < n+1 :=
        fun u hu => (bound u (List.mem_cons_of_mem _ hu)).trans (Nat.lt_succ_self n)
      rw [Chain.gatesFrom,marks_cons,greatest x y n hx hy,ih (n+1) n z (Nat.lt_succ_self _) (by omega) later]
      change (false = false ∧ n = v) ∨ (n+1 ≤ v ∧ v < n+1+((w::ws).length-1)) ↔ _
      simp only [true_and,List.length_cons]
      omega

private theorem chain_marks (n : Nat) (vs : List Nat) (bound : ∀ v ∈ vs,v < n) (v : Nat) :
    Marks (Chain.chain n vs) v ↔ n ≤ v ∧ v < Chain.cursor n vs := by
  rcases vs with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · simp [Chain.chain,Chain.cursor,Marks]
  · simp [Chain.chain,Chain.cursor,Marks]
  · rw [Chain.chain,gates_marks rest n x y (bound x (by simp)) (bound y (by simp))]
    · simp only [Chain.cursor,List.length_cons]
      omega
    · exact fun u hu => bound u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))

private theorem cursor_ge (n : Nat) (vs : List Nat) : n ≤ Chain.cursor n vs :=
  Nat.le_add_right _ _

private theorem end_ge (sys : XORSAT.System) (n : Nat) : n ≤ Chain.endAt n sys := by
  induction sys generalizing n with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact (cursor_ge n e.vars).trans (ih _)

private theorem end_value (sys : XORSAT.System) (n : Nat) :
    Chain.endAt n sys = n + (sys.map fun e => e.vars.length-3).sum := by
  induction sys generalizing n with
  | nil => rfl
  | cons e es ih => simp only [Chain.endAt,ih,Chain.cursor,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem encode_marks (sys : XORSAT.System) (n : Nat)
    (bound : ∀ e ∈ sys, ∀ v ∈ e.vars,v < n) (v : Nat) :
    Marks (Chain.encode n sys) v ↔ n ≤ v ∧ v < Chain.endAt n sys := by
  induction sys generalizing n with
  | nil => simp [Chain.encode,Marks,Chain.endAt]
  | cons e es ih =>
    have later : ∀ r ∈ es, ∀ u ∈ r.vars,u < Chain.cursor n e.vars := fun r hr u hu =>
      (bound r (List.mem_cons_of_mem _ hr) u hu).trans_le (cursor_ge n e.vars)
    rw [Chain.encode,marks_append,chain_marks n e.vars (bound e List.mem_cons_self),
      ih _ later]
    have next := cursor_ge n e.vars
    have last := end_ge es (Chain.cursor n e.vars)
    change ((n ≤ v ∧ v < Chain.cursor n e.vars) ∨
      (Chain.cursor n e.vars ≤ v ∧ v < Chain.endAt (Chain.cursor n e.vars) es)) ↔
      n ≤ v ∧ v < Chain.endAt (Chain.cursor n e.vars) es
    omega

private def Peer (gs : List Gate) (e : Gate) : Prop :=
  ∃ g ∈ gs, equation g ≠ equation e ∧ highest (equation e) ∈ (equation g).vars

private theorem peer_mono {gs hs : List Gate} (incl : gs ⊆ hs) {g : Gate} (p : Peer gs g) :
    Peer hs g := by
  obtain ⟨r,hr,other,seen⟩ := p
  exact ⟨r,incl hr,other,seen⟩

private theorem next_gate (n x y z w : Nat) (tail : List Nat) (hx : x < n) (hy : y < n) :
    Peer (Chain.gatesFrom (n+1) n z (w::tail)) (x,y,n,false) := by
  rw [Peer,greatest x y n hx hy]
  cases tail with
  | nil =>
    refine ⟨(n,z,w,true),by simp [Chain.gatesFrom],?_,by simp [equation]⟩
    intro same
    have contradictionHere : true = false := congrArg AffineEquation.rhs same
    contradiction
  | cons t tail =>
    refine ⟨(n,z,n+1,false),by simp [Chain.gatesFrom],?_,by simp [equation]⟩
    intro same
    have sameFirst := congrArg (fun e : AffineEquation Nat => e.vars.getD 0 0) same
    change n = x at sameFirst
    exact hx.ne sameFirst.symm

private theorem gates_peer (vs : List Nat) (n x y : Nat)
    (hx : x < n) (hy : y < n) (bound : ∀ v ∈ vs,v < n) (e : Gate)
    (used : e ∈ Chain.gatesFrom n x y vs) (even : (equation e).rhs = false) :
    Peer (Chain.gatesFrom n x y vs) e := by
  induction vs generalizing n x y with
  | nil => exact (List.not_mem_nil used).elim
  | cons z rest ih =>
    cases rest with
    | nil =>
      have equal : e = (x,y,z,true) := List.mem_singleton.mp (by simpa only [Chain.gatesFrom] using used)
      subst e
      contradiction
    | cons w ws =>
      simp only [Chain.gatesFrom,List.mem_cons] at used
      rw [Chain.gatesFrom]
      rcases used with rfl | there
      · exact peer_mono (fun _ h => List.mem_cons_of_mem _ h) (next_gate n x y z w ws hx hy)
      · have hz : z < n+1 := (bound z (by simp)).trans (Nat.lt_succ_self n)
        have later : ∀ u ∈ w::ws,u < n+1 :=
          fun u hu => (bound u (List.mem_cons_of_mem _ hu)).trans (Nat.lt_succ_self n)
        exact peer_mono (fun _ h => List.mem_cons_of_mem _ h)
          (ih (n+1) n z (Nat.lt_succ_self _) hz later there)

private theorem chain_peer (n : Nat) (vs : List Nat) (bound : ∀ v ∈ vs,v < n)
    {e : Gate} (used : e ∈ Chain.chain n vs) (even : (equation e).rhs = false) :
    Peer (Chain.chain n vs) e := by
  rcases vs with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · exact (List.not_mem_nil used).elim
  · exact (List.not_mem_nil used).elim
  · exact gates_peer rest n x y (bound x (by simp)) (bound y (by simp))
      (fun v hv => bound v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))) e used even

private theorem encode_peer (sys : XORSAT.System) (n : Nat)
    (bound : ∀ e ∈ sys, ∀ v ∈ e.vars,v < n) {g : Gate}
    (used : g ∈ Chain.encode n sys) (even : (equation g).rhs = false) :
    Peer (Chain.encode n sys) g := by
  induction sys generalizing n with
  | nil => exact (List.not_mem_nil used).elim
  | cons e es ih =>
    rcases List.mem_append.mp used with first | later
    · exact peer_mono (fun _ h => List.mem_append_left _ h)
        (chain_peer n e.vars (bound e List.mem_cons_self) first even)
    · exact peer_mono (fun _ h => List.mem_append_right _ h) (ih (Chain.cursor n e.vars)
        (fun r hr v hv => (bound r (List.mem_cons_of_mem _ hr) v hv).trans_le (cursor_ge n _)) later)

private theorem in_repeated {gs : List Gate} {e : AffineEquation Nat} :
    e ∈ AffineScopedImage.repeated gs ↔ ∃ g ∈ gs, equation g = e := by
  constructor
  · intro seen
    obtain ⟨g,hg,where_⟩ := List.mem_flatMap.mp seen
    exact ⟨g,hg,(List.mem_replicate.mp where_).2.symm⟩
  · rintro ⟨g,hg,rfl⟩
    exact List.mem_flatMap.mpr ⟨g,hg,by simp⟩

private theorem start_system (job : Job) : ∀ e ∈ job.1, ∀ v ∈ e.vars, v < Chain.startAt job :=
  fun e he _ hv => Nat.lt_succ_of_le (List.le_max?_getD_of_mem
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hv⟩)))

private theorem start_base (job : Job) : ∀ v ∈ job.2.vars, v < Chain.startAt job :=
  fun _ hv => Nat.lt_succ_of_le (List.le_max?_getD_of_mem (List.mem_append_right _ hv))

private theorem image_body (job : Job) (legal : Chain.OddWide job.1) (thin : ∀ r ∈ job.2,r.length ≤ 2) :
    body (Chain.rawSource job) = job.2 :=
  congrArg Prod.snd (Chain.read_raw_source job legal thin)

theorem image_hidden (job : Job) (legal : Chain.OddWide job.1) (thin : ∀ r ∈ job.2,r.length ≤ 2) (v : Nat) :
    v ∈ hidden (extractJob (Chain.rawSource job)) ↔
      Chain.startAt job ≤ v ∧ v < Chain.endAt (Chain.startAt job) job.1 := by
  let gs := Chain.encode (Chain.startAt job) job.1
  have picked : (extractJob (Chain.rawSource job)).1 = AffineScopedImage.repeated gs :=
    AffineScopedImage.extract_reify gs job.2 thin
  have base : (extractJob (Chain.rawSource job)).2 = job.2 := image_body job legal thin
  rw [mem_hidden,picked,base,← encode_marks job.1 (Chain.startAt job) (start_system job)]
  constructor
  · rintro ⟨e,he,even,_,largest,_⟩
    obtain ⟨g,hg,rfl⟩ := in_repeated.mp he
    exact ⟨g,hg,even,largest⟩
  · rintro ⟨g,hg,even,largest⟩
    obtain ⟨peer,inPeer,distinct,shared⟩ := encode_peer job.1 (Chain.startAt job) (start_system job) hg even
    have peerTest : hasPeer (AffineScopedImage.repeated gs) (equation g) = true :=
      List.any_eq_true.mpr ⟨_,in_repeated.mpr ⟨peer,inPeer,rfl⟩,
        Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr distinct,List.contains_iff_mem.mpr shared⟩⟩
    refine ⟨_,in_repeated.mpr ⟨g,hg,rfl⟩,even,peerTest,largest,?_⟩
    intro used
    have low := start_base job v used
    have high := (encode_marks job.1 (Chain.startAt job) (start_system job) v).mp ⟨g,hg,even,largest⟩
    exact (Nat.not_lt_of_ge high.1) low

private theorem gate_at_row {g : Gate} {r : Clause Nat} (used : r ∈ AffineCertificate.rows g) :
    r.length = 3 ∧ AffineCertificate.gateAt r = g := by
  rcases g with ⟨x,y,z,b⟩
  simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> cases b <;> exact ⟨rfl,rfl⟩

theorem image_checks (job : Job) (thin : ∀ r ∈ job.2,r.length ≤ 2) :
    check (Chain.rawSource job) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply Bool.or_eq_true_iff.mpr
  rcases List.mem_append.mp hr with gate | base
  · obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp gate
    obtain ⟨size,which⟩ := gate_at_row used
    right
    unfold AffineCertificate.eligible
    rw [size,which]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,List.all_eq_true.mpr (fun s hs =>
      AffineCertificate.covers_of_mem (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,hg,hs⟩)))⟩
  · exact Or.inl (decide_eq_true (thin r base))

private theorem model_over_interval {f : CNF Nat} {job : Job}
    (perm : f.Perm (Chain.rawSource job)) (legal : Chain.OddWide job.1) (thin : ∀ r ∈ job.2,r.length ≤ 2)
    (a : Nat → Bool) :
    (∃ b, Cofactor.AgreesOutside (hidden (extractJob f)) b a ∧ f.eval b = true) ↔
      job.1.Holds a ∧ job.2.eval a = true := by
  have inRange (v : Nat) := (hidden_permuted perm v).trans (image_hidden job legal thin v)
  have eval (b : Nat → Bool) : f.eval b = true ↔ (Chain.rawSource job).eval b = true := by
    simp only [CNF.eval_eq_true_iff,perm.mem_iff]
  rw [Chain.raw_source_exact job legal a]
  constructor
  · rintro ⟨b,agree,model⟩
    exact ⟨b,fun v hv => agree v (fun used => (Nat.not_lt_of_ge (inRange v |>.mp used).1) hv), (eval b).mp model⟩
  · rintro ⟨b,agree,model⟩
    let last := Chain.endAt (Chain.startAt job) job.1
    let completed := fun v => if v < last then b v else a v
    refine ⟨completed,?_,(eval completed).mpr ?_⟩
    · intro v outside
      by_cases below : v < last
      · have low : v < Chain.startAt job := by
          by_contra contra
          exact outside ((inRange v).mpr ⟨Nat.le_of_not_gt contra,below⟩)
        exact (ite_eq_left below).trans (agree v low)
      · exact ite_eq_right below
    · apply (CNF.eval_congr ?_).trans model
      intro v used
      have bound := Chain.raw_source_names job v used
      rw [← end_value] at bound
      exact ite_eq_left bound

theorem recover_permuted_image {f : CNF Nat} {job : Job}
    (perm : f.Perm (Chain.rawSource job)) (legal : Chain.OddWide job.1)
    (thin : ∀ r ∈ job.2,r.length ≤ 2) :
    ∃ out, run f = some out ∧ ∀ a, out.1.Holds a ∧ out.2.eval a = true ↔ job.1.Holds a ∧ job.2.eval a = true := by
  have checkHere : check f = true := (check_permuted perm).trans (image_checks job thin)
  let j := extractJob f
  let out : Job := (AffineRows.project j.1 (hidden j),j.2)
  have hit : run f = some out := by simp only [run,checkHere,ite_true,out,j]
  exact ⟨out,hit,fun a => (run_exact hit a).trans (model_over_interval perm legal thin a)⟩

open ProductCoverage.Barrier

theorem recover_distinct_permuted (f raw : CNF Nat)
    (perm : raw.Perm (Chain.rawSource (DistinctEntry.job (padded f)))) :
    ∃ out, run raw = some out ∧ ∀ a,
      out.1.Holds a ∧ out.2.eval a = true ↔
        (DistinctEntry.job (padded f)).1.Holds a ∧ (DistinctEntry.job (padded f)).2.eval a = true :=
  recover_permuted_image perm (Chain.distinct_entry_odd_wide _) (fun _ => DistinctEntry.base_binary)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.SharedAux

