import Kernel.Proofs.EgressRunFetch
import Kernel.Proofs.ServiceTailTriggers
import Kernel.Spec.Guarantees.Dma

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

def Unposted (d : Ena.Device) : Prop :=
  d.ctrl.txTail = none ∧ d.ctrl.txPending = [] ∧ d.ctrl.txCompleted = 0 ∧
    ∀ q, d.tx = some q → q.head = 0

private abbrev nonCompletion : DmaCause → Prop
  | .txCq .. => False
  | _ => True

private structure Startup (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  state : Unposted s.nic
  log : ∀ x ∈ s.journalRev, nonCompletion x.cause

namespace Startup

private theorem fold {α : Type} (h : Startup s) {xs : List α}
    {f : Kernel.Proofs.Checked.Ena.Step cfg m → α → Kernel.Proofs.Checked.Ena.Step cfg m}
    (step : ∀ t, Startup t → ∀ a, Startup (f t a)) : Startup (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons a xs ih => exact ih (step s h a)

private theorem byte (h : Startup s) (a : Nat) (v : UInt8) {c : DmaCause}
    (ok : nonCompletion c) : Startup (putByte s a v c) := by
  dsimp only [putByte]
  split
  · refine ⟨h.state,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact ok
    · exact h.log w mem
  · exact h

private theorem write_field (h : Startup s) (a len v : Nat) {c : DmaCause}
    (ok : nonCompletion c) : Startup (putField s a len v c) :=
  h.fold fun _ ht _ => ht.byte _ _ ok

private theorem bytes (h : Startup s) (a : Nat) (data : ByteArray) {c : DmaCause}
    (ok : nonCompletion c) : Startup (putBytes s a data c) :=
  h.fold fun _ ht _ => ht.byte _ _ ok

private theorem reg (h : Startup s) (a v : Nat) : Startup (setReg s a v) :=
  h.write_field _ _ _ trivial

private def data (m : ControllerState) := (m.txTail,m.txPending,m.txCompleted)

private theorem ctrl (h : Startup s) (u : ControllerState) (same : data u = data s.nic.ctrl) :
    Startup (withCtrl s u) := by
  obtain ⟨tail,rest⟩ := Prod.mk.inj same
  obtain ⟨pending,count⟩ := Prod.mk.inj rest
  exact ⟨⟨tail.trans h.state.1,pending.trans h.state.2.1,
    count.trans h.state.2.2.1,h.state.2.2.2⟩,h.log⟩

private theorem ctrl_idle (h : Startup s) (u : ControllerState)
    (tail : u.txTail = none) (pending : u.txPending = []) (count : u.txCompleted = 0) :
    Startup (withCtrl s u) :=
  ⟨⟨tail,pending,count,h.state.2.2.2⟩,h.log⟩

private theorem queue_set (h : Startup s) (tx : Bool) (q : IoQueue)
    (head : tx = true → q.head = 0) : Startup (withQueue s tx q) := by
  cases tx
  · exact ⟨h.state,h.log⟩
  · refine ⟨⟨h.state.1,h.state.2.1,h.state.2.2.1,?_⟩,h.log⟩
    intro r eq
    have same : q = r := Option.some.inj eq
    exact same ▸ head rfl

private theorem bumpHead (h : Startup s) (n : Nat) :
    Startup {s with nic := {s.nic with adminHead := n}} := ⟨h.state,h.log⟩

private theorem branch {p : Prop} [Decidable p] {t : Kernel.Proofs.Checked.Ena.Step cfg m}
    (h : Startup s) (g : Startup t) : Startup (if p then s else t) := by
  split <;> assumption

private theorem consume_ok {one : Kernel.Proofs.Checked.Ena.Step cfg m → Option (Kernel.Proofs.Checked.Ena.Step cfg m)}
    (h : Startup s) (step : ∀ t u, Startup t → one t = some u → Startup u) (n : Nat) :
    Startup (consume one s n) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [consume]
    cases eq : one s with
    | none => exact h
    | some u => exact ih (step s u h eq)

private theorem notify (h : Startup s) (tail : Nat) : Startup (ioNotify s false tail) := by
  simp only [ioNotify, Id.run, pure, Bool.false_eq_true, ite_false]
  repeat' first
    | with_reducible exact h
    | with_reducible apply ctrl
    | with_reducible apply queue_set
    | rfl
    | exact (fun eq => (Bool.false_ne_true eq).elim)
    | split

private theorem resets (h : Startup s) (v : Nat) : Startup (reset s v) := by
  simp only [reset,h.state.2.1,List.isEmpty_nil,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false]
  split
  · apply reg
    apply fold
    · exact ⟨⟨rfl,rfl,rfl,by intro q eq; cases eq⟩,h.log⟩
    · exact fun _ ht _ => ht.reg _ _
  · split
    · apply reg
      exact ⟨⟨rfl,rfl,rfl,by intro q eq; cases eq⟩,h.log⟩
    · exact h

private theorem trigger (h : Startup s) (e : MmioWriteEvent) (hit : e.offset ∈ triggers)
    (noTx : e.offset ≠ Reg.txSqDb) : Startup (handle s e) := by
  have armed := h.reg e.offset sentinel.toNat
  have kind : e.offset = Reg.devCtl ∨ e.offset = Reg.mmioRead ∨ e.offset = Reg.aqDb ∨
      e.offset = Reg.rxSqDb ∨ e.offset = Reg.aenqHead := by
    simpa only [triggers,List.mem_cons,List.not_mem_nil,or_false,noTx,false_or] using hit
  simp only [handle]
  split
  · exact armed.resets _
  rename_i h1
  split
  · exact armed.ctrl _ rfl
  rename_i h2
  split
  · exact armed
  split
  · exact branch (armed.ctrl _ rfl) armed
  rename_i h3
  split
  · exact branch (armed.ctrl _ rfl) armed
  rename_i h4
  split
  · exact armed.notify _
  rename_i h5
  simp only [beq_iff_eq] at h1 h2 h3 h4 h5
  exact (h4 ((((kind.resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h5)).elim

private theorem words (h : Startup s) (a : Nat) (ws : List Nat) :
    Startup (putWords s a ws) := by
  unfold putWords
  apply h.fold
  rintro t ht ⟨w,i⟩
  exact ht.write_field _ _ _ trivial

private theorem cq (h : Startup s) (cmd : ByteArray) (out : Nat) :
    Startup (createCq s cmd out).1 := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible exact h
    | with_reducible apply write_field
    | with_reducible apply queue_set
    | with_reducible apply ctrl
    | exact trivial
    | exact fun _ => rfl
    | rfl
    | split
  all_goals simp only [data,h.state.2.2.1]

private theorem sq (h : Startup s) (cmd : ByteArray) (out : Nat) :
    Startup (createSq s cmd out).1 := by
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply write_field
    | with_reducible apply queue_set
    | with_reducible exact h.ctrl _ rfl
    | exact trivial
    | exact fun _ => rfl
    | split

private theorem destroy_sq (h : Startup s) (cmd : ByteArray) :
    Startup (destroySq s cmd).1 := by
  cases tx : (field cmd 6 1 / 32 == 1) <;>
    simp only [destroySq,Id.run,pure,tx,queue,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    repeat' first
      | with_reducible exact h
      | with_reducible apply queue_set
      | with_reducible apply ctrl
      | exact fun eq => (Bool.false_ne_true eq).elim
      | rfl
      | split
  all_goals first
    | (intro _; dsimp only; apply h.state.2.2.2; assumption)
    | (simp only [data,h.state.1]; done)

private theorem choose {p : Prop} [Decidable p] {x y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (h : Startup x.1) (g : Startup y.1) : Startup (if p then x else y).1 := by
  split <;> assumption

private theorem drop_tx (h : Startup s) (u : ControllerState) (same : data u = data s.nic.ctrl) :
    let t := withCtrl s u
    Startup {t with nic := {t.nic with tx := none}} :=
  let ht := h.ctrl u same
  ⟨⟨ht.state.1,ht.state.2.1,ht.state.2.2.1,by intro q eq; cases eq⟩,ht.log⟩

private theorem drop_rx (h : Startup s) (u : ControllerState) (same : data u = data s.nic.ctrl) :
    let t := withCtrl s u
    Startup {t with nic := {t.nic with rx := none}} :=
  let ht := h.ctrl u same
  ⟨ht.state,ht.log⟩

private theorem destroy_cq (h : Startup s) (cmd : ByteArray) :
    Startup (destroyCq s cmd).1 := by
  simp only [destroyCq,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible apply queue_set
    | with_reducible exact h.drop_tx _ rfl
    | with_reducible exact h.drop_rx _ rfl
    | with_reducible apply ctrl
    | exact fun eq => (Bool.false_ne_true eq).elim
    | rfl
    | split
  all_goals first
    | (intro _; dsimp only; apply h.state.2.2.2; assumption)
    | (simp only [data,h.state.1]; done)

private theorem command (h : Startup s) (cmd : ByteArray) (out : Nat) :
    Startup (adminCommand s cmd out).1 := by
  simp only [adminCommand]
  split
  · exact h.sq _ _
  · exact h.destroy_sq _
  · exact h.cq _ _
  · exact h.destroy_cq _
  all_goals
    repeat' first
      | with_reducible apply choose
      | with_reducible exact h
      | with_reducible exact h.ctrl _ rfl
      | with_reducible apply write_field
      | with_reducible apply bytes
      | with_reducible exact h.words _ _
      | exact trivial
      | split

private theorem one (i : Ena.Input) (aq acq depth cdepth : Nat) (s t : Kernel.Proofs.Checked.Ena.Step cfg m)
    (h : Startup s) (eq : adminOne i aq acq depth cdepth s = some t) : Startup t := by
  dsimp only [adminOne] at eq
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨cmd,_,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain rfl := Option.some.inj eq
  let out := ringEntry acq cdepth 64 s.nic.adminHead
  have first := h.write_field (out + 4) 60 0 (c := .other) trivial
  have result := choose (p := (i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (x := (putField s (out+4) 60 0,i.adminError.toNat)) first (first.command cmd out)
  apply bumpHead
  repeat' first
    | with_reducible exact result
    | with_reducible apply branch
    | with_reducible apply write_field
    | with_reducible apply ctrl
    | exact trivial
    | rfl

private theorem admin (h : Startup s) (i : Ena.Input) (tail : Nat) :
    Startup (adminNotify i s tail) := by
  simp only [adminNotify,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible exact h.consume_ok (one i _ _ _ _) _
    | split

private theorem read_request (h : Startup s) (v : Nat) : Startup (readless s v) := by
  simp only [readless]
  split
  · repeat' with_reducible apply write_field
    all_goals first | exact h | exact trivial
  · exact h

private theorem control (h : Startup s) (i : Ena.Input) : Startup (serviceControl s i) := by
  unfold serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i initial done send offer run old
  have send_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : Startup t) : Startup (send () t) := by
    simp only [send,done,pure]
    split
    · apply branch
      · apply ctrl_idle
        · exact ((ht.bytes _ _ trivial).bytes _ _ trivial).write_field _ _ _ trivial
        · exact ht.state.1
        · exact ht.state.2.1
        · exact ht.state.2.2.1
      · exact ht
    · exact ht
  have offer_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : Startup t) : Startup (offer () t) := by
    simp only [offer]
    split
    · rename_i event _
      apply branch
      · apply branch
        · exact send_ok (ht.ctrl {t.nic.ctrl with
            pendingEvents := t.nic.ctrl.pendingEvents ++ [event.data]} rfl)
        · exact send_ok ht
      · exact send_ok ht
    · exact send_ok ht
  have run_ok {t : Kernel.Proofs.Checked.Ena.Step cfg m} (ht : Startup t) : Startup (run () t) := by
    simp only [run]
    split
    · exact branch (offer_ok ((ht.ctrl {t.nic.ctrl with adminTail := none} rfl).admin _ _)) (offer_ok ht)
    · exact offer_ok ht
  simp only [old,initial]
  split
  · exact branch (run_ok ((h.ctrl {s.nic.ctrl with readRequest := none} rfl).read_request _)) (run_ok h)
  · exact run_ok h

private theorem pending (h : Startup s) (i : Ena.Input) : Startup (finishRx s i) := by
  simp only [finishRx,writeRxCq]
  split
  · split
    · apply queue_set
      · repeat' with_reducible apply write_field
        all_goals first | exact trivial | apply ctrl
        all_goals first | exact h | rfl
      · exact fun eq => (Bool.false_ne_true eq).elim
    · exact h
  · exact h

private theorem triggers_ok (h : Startup s) (xs : List MmioWriteEvent)
    (all : ∀ e ∈ xs, e.offset ∈ triggers ∧ e.offset ≠ Reg.txSqDb) :
    Startup (xs.foldl handle s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hit,skip⟩ := all x (.head _)
    exact ih (h.trigger x hit skip) (fun e he => all e (.tail _ he))

private theorem empty (h : Startup s) : Dma.txCompletionWrites s.journal = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x mem
  have ok := h.log x (List.mem_reverse.mp mem)
  cases hx : x.cause <;> rw [hx] at ok <;> first | contradiction | exact Bool.false_ne_true

end Startup

theorem Unposted.prepare {d : Ena.Device} (pre : Unposted d) (i : Ena.Input)
    (skip : ∀ e ∈ barEvents cfg m, e.offset ≠ Reg.txSqDb) :
    let t := prepared cfg d m i
    Unposted t.nic ∧ Dma.txCompletionWrites t.journal = [] := by
  have start : Startup (beginStep cfg d m) := ⟨pre,by intro x mem; cases mem⟩
  have all (e : MmioWriteEvent) (he : e ∈ barEvents cfg m) :
      e.offset ∈ triggers ∧ e.offset ≠ Reg.txSqDb := by
    obtain ⟨k,hk,out⟩ := List.mem_filterMap.mp he
    exact ⟨(Service.Shadow.captured_at out).symm ▸ hk,skip e he⟩
  have done := ((start.triggers_ok _ all).control i).pending i
  have final : Startup (prepared cfg d m i) :=
    done.fold fun _ ht _ => Startup.branch ht (ht.reg _ _)
  exact ⟨final.state,final.empty⟩

end Kernel.Proofs.Direct.EgressRun
