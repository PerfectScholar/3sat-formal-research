import ResidualBinaryBankHullBarrierComplexity
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceBackdoorNative

namespace CanonicalResidual.BinaryBankHull.LogSelector

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open GuardedCoreProjection (Projects)

set_option maxRecDepth 5000
set_option maxHeartbeats 500000

abbrev Word := List Bool

def width (fs : Banks) : Nat := Nat.log 2 (fs.length + 1) + 1

def publicName (v : Nat) : Nat := v * 3

def selector (j : Nat) : Nat := j * 3 + 1

def flag (k i j : Nat) : Nat := (i * (k+1) + j) * 3 + 2

def impossibleBank : CNF Nat := [[]]

def entry (fs : Banks) (i : Nat) : CNF Nat := fs.getD i impossibleBank

def trigger (k i : Nat) (p : Bool × Nat) : Clause Nat :=
  [(flag k i p.2,false),(selector p.2,!p.1),(flag k i (p.2+1),true)]

def guard (leaf : Nat) (r : Clause Nat) : Clause Nat := (leaf,false) :: r.relabel publicName

def block (fs : Banks) (k : Nat) (code : Word × Nat) : CNF Nat :=
  [(flag k code.2 0,true)] ::
    (code.1.zipIdx.map (trigger k code.2) ++ (entry fs code.2).map (guard (flag k code.2 k)))

def encode (fs : Banks) : CNF Nat :=
  let k := width fs
  (enumList k).zipIdx.flatMap (block fs k)

def ports (fs : Banks) : List Nat := (names fs).map publicName

def lift (a : Nat → Bool) : Nat → Bool := fun x => a (x/3)

private theorem encode_capacity (fs : Banks) : fs.length ≤ (enumList (width fs)).length := by
  rw [length_enumList,width]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (fs.length + 1)).le |> (Nat.le_succ _).trans

theorem code_count (fs : Banks) : (enumList (width fs)).length ≤ 2 * (fs.length + 1) := by
  rw [length_enumList,width,pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

private theorem word_nodup (k : Nat) : (enumList k).Nodup :=
  (nodup_enum k).map List.ofFn_injective

private theorem word_length {k : Nat} {w : Word} {i : Nat} (hit : (w,i) ∈ (enumList k).zipIdx) :
    w.length = k := mem_enumList.mp (List.fst_mem_of_mem_zipIdx hit)

private theorem word_at {k : Nat} {w : Word} {i : Nat} (hit : (w,i) ∈ (enumList k).zipIdx) :
    (enumList k).getD i [] = w := by
  rw [List.getD_eq_getElem?_getD,List.mk_mem_zipIdx_iff_getElem?.mp hit]
  rfl

private theorem word_index {k i j : Nat} {w : Word}
    (left : (w,i) ∈ (enumList k).zipIdx) (right : (w,j) ∈ (enumList k).zipIdx) : i = j := by
  obtain ⟨hi,eqi⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp left)
  obtain ⟨hj,eqj⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp right)
  exact (word_nodup k).getElem_inj_iff.mp (eqi.trans eqj.symm)

private theorem from_block {fs : Banks} {code : Word × Nat} {r : Clause Nat}
    (hit : code ∈ (enumList (width fs)).zipIdx) (used : r ∈ block fs (width fs) code) : r ∈ encode fs :=
  List.mem_flatMap.mpr ⟨code,hit,used⟩

private theorem trigger_eval (a : Nat → Bool) (k i j : Nat) (b : Bool) :
    (trigger k i (b,j)).eval a = true ↔
      (a (flag k i j) = true → a (selector j) = b → a (flag k i (j+1)) = true) := by
  unfold trigger
  cases h₀ : a (flag k i j) <;> cases h₁ : a (selector j) <;> cases b <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁]

private theorem guard_eval (a : Nat → Bool) (leaf : Nat) (r : Clause Nat) :
    (guard leaf r).eval a = true ↔ (a leaf = true → r.eval (a ∘ publicName) = true) := by
  cases yes : a leaf <;> simp [guard,Clause.eval_cons,Literal.eval,Clause.eval_relabel,yes]

private theorem relate_selected {fs : Banks} {out : Nat → Bool} (good : (encode fs).eval out = true)
    {w : Word} {i : Nat} (hit : (w,i) ∈ (enumList (width fs)).zipIdx)
    (selectorReads : ∀ j,(h : j < w.length) → out (selector j) = w[j]) :
    (entry fs i).eval (out ∘ publicName) = true := by
  let k := width fs
  have len : w.length = k := word_length hit
  have eval := (CNF.eval_eq_true_iff ..).mp good
  have flags (j : Nat) (fits : j ≤ k) : out (flag k i j) = true := by
    induction j with
    | zero =>
      have root := eval [(flag k i 0,true)] (from_block hit List.mem_cons_self)
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using root
    | succ j ih =>
      have step : j < w.length := by omega
      have atCode : (w[j],j) ∈ w.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [step])
      have inside : trigger k i (w[j],j) ∈ block fs k (w,i) :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem atCode))
      exact (trigger_eval out k i j w[j]).mp (eval _ (from_block hit inside))
        (ih (by omega)) (selectorReads j step)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have inside : guard (flag k i k) r ∈ block fs k (w,i) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hr))
  exact (guard_eval out _ r).mp (eval _ (from_block hit inside)) (flags k le_rfl)

private def equalPrefix (x y : Word) (j : Nat) : Bool :=
  (List.range j).all fun t => x.getD t false == y.getD t false

private theorem prefix_succ (x y : Word) (j : Nat) :
    equalPrefix x y (j+1) = (equalPrefix x y j && (x.getD j false == y.getD j false)) := by
  simp [equalPrefix,List.range_succ]

private theorem prefix_all {x y : Word} {k : Nat} (hx : x.length = k) (hy : y.length = k)
    (matchAll : equalPrefix x y k = true) : x = y := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro j hxj hyj
  have pair := List.all_eq_true.mp matchAll j (List.mem_range.mpr (by omega : j < k))
  simpa only [List.getD_eq_getElem _ _ hxj,List.getD_eq_getElem _ _ hyj,beq_iff_eq] using pair

private def extend (k : Nat) (w : Word) (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 3 = 0 then a (v/3)
  else if v % 3 = 1 then w.getD (v/3) false
  else equalPrefix ((enumList k).getD ((v/3)/(k+1)) []) w ((v/3)%(k+1))

private theorem extend_public (k : Nat) (w : Word) (a : Nat → Bool) (j : Nat) :
    extend k w a (publicName j) = a j := by
  unfold extend publicName
  have q : j*3/3 = j := by omega
  have r : j*3%3 = 0 := by omega
  rw [q,r,ite_eq_left rfl]

private theorem extend_selector (k : Nat) (w : Word) (a : Nat → Bool) (j : Nat) :
    extend k w a (selector j) = w.getD j false := by
  unfold extend selector
  have q : (j*3+1)/3 = j := by omega
  have r : (j*3+1)%3 = 1 := by omega
  rw [q,r,ite_eq_right (by decide),ite_eq_left rfl]

private theorem extend_flag (k : Nat) (w : Word) (a : Nat → Bool) (i j : Nat) (inside : j ≤ k) :
    extend k w a (flag k i j) = equalPrefix ((enumList k).getD i []) w j := by
  let z := i*(k+1)+j
  have q : (z*3+2)/3 = z := by omega
  have r : (z*3+2)%3 = 2 := by omega
  have row : z/(k+1) = i := by
    unfold z
    rw [Nat.mul_comm i (k+1),Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have col : z%(k+1) = j := by
    unfold z
    rw [Nat.mul_comm i (k+1),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  change (if (z*3+2)%3 = 0 then a ((z*3+2)/3)
    else if (z*3+2)%3 = 1 then w.getD ((z*3+2)/3) false
    else equalPrefix ((enumList k).getD (((z*3+2)/3)/(k+1)) []) w (((z*3+2)/3)%(k+1))) = _
  rw [q,r,ite_eq_right (by decide),ite_eq_right (by decide),row,col]

private theorem constructed_model {fs : Banks} {a : Nat → Bool} {w : Word} {i : Nat}
    (chosen : (w,i) ∈ (enumList (width fs)).zipIdx) (model : (entry fs i).eval a = true) :
    (encode fs).eval (extend (width fs) w a) = true := by
  let k := width fs
  let out := extend k w a
  have publicEq : out ∘ publicName = a := funext (extend_public k w a)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨⟨word,j⟩,hcode,inside⟩ := List.mem_flatMap.mp hr
  have len : word.length = k := word_length hcode
  have name : (enumList k).getD j [] = word := word_at hcode
  have readState (t : Nat) (pos : t ≤ k) : out (flag k j t) = equalPrefix word w t :=
    (extend_flag k w a j t pos).trans (congrArg (fun u => equalPrefix u w t) name)
  have readBit (t : Nat) : out (selector t) = w.getD t false := extend_selector k w a t
  rcases List.mem_cons.mp inside with rfl | tail
  · have root : out (flag k j 0) = true := by rw [readState 0 (by omega)]; rfl
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using root
  · rcases List.mem_append.mp tail with steps | exitRows
    · obtain ⟨⟨b,t⟩,hit,rfl⟩ := List.mem_map.mp steps
      obtain ⟨lt,bit⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hit)
      change t < word.length at lt
      apply (trigger_eval out k j t b).mpr
      rw [readState t (by omega),readState (t+1) (by omega),prefix_succ,readBit t,
        List.getD_eq_getElem _ _ lt,bit]
      intro earlier selected
      rw [earlier,selected]
      simp
    · obtain ⟨row,used,rfl⟩ := List.mem_map.mp exitRows
      apply (guard_eval out _ row).mpr
      change out (flag k j k) = true → row.eval (out ∘ publicName) = true
      rw [readState k le_rfl,publicEq]
      intro matched
      have eq := prefix_all len (word_length chosen) matched
      have sameWord : (w,j) ∈ (enumList k).zipIdx := eq ▸ hcode
      have chosenIndex := word_index sameWord chosen
      exact (CNF.eval_eq_true_iff ..).mp model _ (chosenIndex ▸ used)

theorem encode_exact (fs : Banks) (a : Nat → Bool) :
    Projects (encode fs) (ports fs) (lift a) ↔ Models fs a := by
  let k := width fs
  constructor
  · rintro ⟨out,good,agreement⟩
    let word := List.ofFn fun j : Fin k => out (selector j.val)
    have used : word ∈ enumList k := mem_enumList.mpr (by simp [word])
    obtain ⟨i,lookup⟩ := List.mem_iff_getElem?.mp used
    have hit : (word,i) ∈ (enumList k).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr lookup
    have check : (entry fs i).eval (out ∘ publicName) = true :=
      relate_selected good hit (fun j hj => by simp [word])
    have index : i < fs.length := by
      by_contra gone
      have eq : fs[i]? = none := List.getElem?_eq_none (by omega)
      simp [entry,List.getD_eq_getElem?_getD,eq,impossibleBank,CNF.eval_cons,Clause.eval_nil] at check
    have present : entry fs i ∈ fs := by
      rw [entry,List.getD_eq_getElem _ _ index]
      exact List.getElem_mem ..
    have covered (x : Nat) (hx : x ∈ (entry fs i).vars) : (out ∘ publicName) x = a x := by
      obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hx
      have belongs : x ∈ names fs := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
        ⟨r,List.mem_flatten.mpr ⟨entry fs i,present,hr⟩,b,hl⟩)
      have eq := agreement (publicName x) (List.mem_map_of_mem belongs)
      simpa [Function.comp_apply,lift,publicName,show x * 3 / 3 = x by omega] using eq
    exact ⟨entry fs i,present,(CNF.eval_congr covered).symm.trans check⟩
  · rintro ⟨g,used,model⟩
    obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp used
    have valid := (List.getElem?_eq_some_iff.mp index).1
    have enough : i < (enumList k).length := valid.trans_le (encode_capacity fs)
    let word := (enumList k)[i]
    have hit : (word,i) ∈ (enumList k).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [word])
    have eq : entry fs i = g := by rw [entry,List.getD_eq_getElem?_getD,index]; rfl
    refine ⟨extend k word a,constructed_model hit (eq.symm ▸ model),?_⟩
    intro n atPort
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp atPort
    exact (extend_public k word a j).trans (by unfold lift publicName; congr 1; omega)


def selectors (fs : Banks) : List Nat := (List.range (width fs)).map selector

private theorem entry_units {fs : Banks} (shape : Barrier.UnitShape fs) {i : Nat} :
    (entry fs i).length ≤ 3 ∧ ∀ r ∈ entry fs i,r.length ≤ 1 := by
  by_cases inside : i < fs.length
  · rw [entry,List.getD_eq_getElem _ _ inside]
    have selected : fs[i] ∈ fs := List.getElem_mem ..
    have h := shape _ selected
    exact ⟨h.1,fun r hr => (h.2.1 r hr).le⟩
  · have none : fs[i]? = none := List.getElem?_eq_none (by omega)
    simp [entry,List.getD_eq_getElem?_getD,none,impossibleBank]

theorem width_three {fs : Banks} (shape : Barrier.UnitShape fs) : ∀ r ∈ encode fs,r.length ≤ 3 := by
  intro r hr
  obtain ⟨⟨w,i⟩,_,used⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp used with rfl | rest
  · exact (by decide : (1 : Nat) ≤ 3)
  rcases List.mem_append.mp rest with mid | tail
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp mid
    exact le_rfl
  · obtain ⟨source,hs,rfl⟩ := List.mem_map.mp tail
    have h := (entry_units shape).2 source hs
    simp only [guard,List.length_cons,Clause.relabel,List.length_map]
    omega

theorem selectors_cover {fs : Banks} (shape : Barrier.UnitShape fs) :
    SourceBackdoor.Cover (SourceBackdoor.supports (encode fs)) (selectors fs) := by
  intro scope used
  obtain ⟨r,hr,three,rfl⟩ := SourceBackdoor.supports_mem.mp used
  obtain ⟨⟨w,i⟩,code,inside⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp inside with rfl | rest
  · cases three
  rcases List.mem_append.mp rest with mid | tail
  · obtain ⟨⟨b,j⟩,here,rfl⟩ := List.mem_map.mp mid
    have len := word_length code
    have fit := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp here)).1
    change j < w.length at fit
    exact ⟨selector j,by simp [trigger],List.mem_map_of_mem (List.mem_range.mpr (fit.trans_eq len))⟩
  · obtain ⟨old,hs,rfl⟩ := List.mem_map.mp tail
    have upper := (entry_units shape).2 old hs
    simp only [guard,List.length_cons,Clause.relabel,List.length_map] at three
    omega

theorem selectors_budget (fs : Banks) : (selectors fs).length ≤ SourceBackdoor.budget (encode fs) := by
  let k := width fs
  have blocks (ls : List (Word × Nat)) : ls.length ≤ (ls.flatMap (block fs k)).length := by
    induction ls with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append,block]
      omega
  have lower := blocks ((enumList k).zipIdx)
  have size : 2^k ≤ (encode fs).length := by
    simpa only [encode,List.length_zipIdx,length_enumList,k] using lower
  rw [selectors,List.length_map,List.length_range,SourceBackdoor.budget]
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (size.trans (Nat.le_succ _))

theorem row_count {fs : Banks} (shape : Barrier.UnitShape fs) :
    (encode fs).length ≤ (2 * (fs.length + 1)) * (width fs + 4) := by
  let k := width fs
  unfold encode
  have each (p : Word × Nat) (h : p ∈ (enumList k).zipIdx) : (block fs k p).length ≤ k + 4 := by
    have len : p.1.length = k := word_length (by simpa only [Prod.eta] using h)
    have entrySize := (entry_units (i := p.2) shape).1
    simp only [block,List.length_cons,List.length_append,List.length_map,List.length_zipIdx,len]
    omega
  refine (List.length_flatMap_le each).trans ?_
  exact Nat.mul_le_mul_right _ (by simpa only [List.length_zipIdx,k] using code_count fs)

private theorem normalizes (a : Nat → Bool) (v : Nat) : lift (a ∘ publicName) (publicName v) = a (publicName v) := by
  change a (publicName (publicName v / 3)) = a (publicName v)
  rw [show publicName v / 3 = v by unfold publicName; omega]

theorem projection_exact (fs : Banks) (a : Nat → Bool) :
    Projects (encode fs) (ports fs) a ↔ Models fs (a ∘ publicName) := by
  rw [← encode_exact]
  have fits (v : Nat) (hp : v ∈ ports fs) : lift (a ∘ publicName) v = a v := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
    exact normalizes a u
  constructor
  · rintro ⟨b,valid,agree⟩
    exact ⟨b,valid,fun v hv => (agree v hv).trans (fits v hv).symm⟩
  · rintro ⟨b,valid,agree⟩
    exact ⟨b,valid,fun v hv => (agree v hv).trans (fits v hv)⟩

abbrev Query := CNF Nat × List Nat

def Represented (q : Query) : Prop :=
  ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧
    ∀ a : Nat → Bool,Projects g q.2 a ↔ Projects q.1 q.2 a

def reduction (f : CNF Nat) : Query :=
  let bank := Barrier.reduce f
  (encode bank,ports bank)

private theorem encoded_promise (fs : Banks) (shape : Barrier.UnitShape fs) :
    (∀ r ∈ encode fs,r.length ≤ 3) ∧
    ∃ xs,SourceBackdoor.Cover (SourceBackdoor.supports (encode fs)) xs ∧
      xs.length ≤ SourceBackdoor.budget (encode fs) :=
  ⟨width_three shape,⟨selectors fs,selectors_cover shape,selectors_budget fs⟩⟩

theorem reduction_promise (f : CNF Nat) :
    (∀ r ∈ (reduction f).1,r.length ≤ 3) ∧
    ∃ xs,SourceBackdoor.Cover (SourceBackdoor.supports (reduction f).1) xs ∧
      xs.length ≤ SourceBackdoor.budget (reduction f).1 :=
  encoded_promise (Barrier.reduce f) (Barrier.reduce_unit_shape f)

private theorem represented_majority (fs : Banks) (repr : Represented (encode fs,ports fs)) :
    BoundaryStates.MajorityClosed (Models fs) := by
  obtain ⟨g,fit,agrees⟩ := repr
  have liftModel (a : Nat → Bool) (model : Models fs a) : Projects g (ports fs) (lift a) :=
    (agrees (lift a)).mpr ((encode_exact fs a).mpr model)
  intro x y z hx hy hz
  let a := fun v => BoundaryStates.majority (x v) (y v) (z v)
  have b : Projects g (ports fs) (lift a) :=
    BinaryCoreSummary.projected_majority g (ports fs) fit
      (lift x) (lift y) (lift z) (liftModel x hx) (liftModel y hy) (liftModel z hz)
  exact (encode_exact fs a).mp ((agrees (lift a)).mp b)

private theorem represented_of_all (fs : Banks) (all : ∀ a, Models fs a) : Represented (encode fs,ports fs) := by
  refine ⟨[],by simp,fun a => ?_⟩
  exact ⟨fun _ => (projection_exact fs a).mpr (all _),fun _ => ⟨a,rfl,fun _ _ => rfl⟩⟩

theorem exactly_binary_iff_unsat (f : CNF Nat) : Represented (reduction f) ↔ f ∉ EUThreeSAT := by
  constructor
  · intro repr
    have closed := represented_majority (Barrier.reduce f) repr
    exact (not_congr (Barrier.prepare_sat f)).mp ((Barrier.majority_iff_unsat _).mp closed)
  · intro no
    have all := (Barrier.universally_iff_unsat (Barrier.prepare f)).mpr ((not_congr (Barrier.prepare_sat f)).mpr no)
    exact represented_of_all (Barrier.reduce f) all

theorem concrete_nonbinary : ¬ Represented (reduction []) := by
  intro represented
  have bad := (exactly_binary_iff_unsat []).mp represented
  have yes : ([] : CNF Nat) ∈ EUThreeSAT := ⟨fun _ used => (List.not_mem_nil used).elim,⟨fun _ => false,rfl⟩⟩
  exact bad yes

theorem two_pins_extend (f : CNF Nat) (a : Nat → Bool) (xs : List Nat) (short : xs.length ≤ 2)
    (inside : xs ⊆ names (Barrier.reduce f)) :
    ∃ b,(encode (Barrier.reduce f)).eval b = true ∧ ∀ v ∈ xs,b (publicName v) = a v := by
  classical
  have missing : ∃ j < 3,j ∉ xs := by
    by_contra no
    have sub : ([0,1,2] : List Nat) ⊆ xs := by
      intro j used
      have cap : j < 3 := by simp at used; omega
      by_contra absent
      exact no ⟨j,cap,absent⟩
    have lower := (by decide : ([0,1,2] : List Nat).Nodup).length_le_of_subset sub
    simp at lower
    omega
  obtain ⟨j,bound,absent⟩ := missing
  let saved := Function.update a j true
  have m : Models (Barrier.reduce f) saved := by
    apply (Barrier.build_meaning _ _).mpr
    have inThree : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases inThree with rfl | rfl | rfl
    · exact .inl (by simp [saved])
    · exact .inr (.inl (by simp [saved]))
    · exact .inr (.inr (.inl (by simp [saved])))
  obtain ⟨b,valid,agrees⟩ := (encode_exact _ _).mpr m
  refine ⟨b,valid,?_⟩
  intro v hv
  have away : v ≠ j := fun same => absent (same ▸ hv)
  have read := agrees (publicName v) (List.mem_map_of_mem (inside hv))
  simpa [lift,publicName,show v*3/3 = v by omega,saved,Function.update_of_ne away] using read


end CanonicalResidual.BinaryBankHull.LogSelector
