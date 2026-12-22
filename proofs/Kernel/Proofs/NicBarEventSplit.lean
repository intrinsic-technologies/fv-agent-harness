import Kernel.Proofs.NicBarAenqRegs
import Kernel.Proofs.DmaRunFifo

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram}

def readPhase (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  if let some request := s.nic.ctrl.readRequest then
    if i.readReady then readless (withCtrl s {s.nic.ctrl with readRequest := none}) request
    else s
  else s

def adminPhase (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  if let some tail := s.nic.ctrl.adminTail then
    if i.adminReady then adminNotify i (withCtrl s {s.nic.ctrl with adminTail := none}) tail
    else s
  else s

def offerEvent (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  let c := s.nic.ctrl
  if let some ev := i.event then
    if c.aenqConfigured && ev.size == 64 && c.produced + c.pendingEvents.length < c.credits then
      let group := field ev 0 2
      if group < 5 && c.groups &&& (1 <<< group) != 0 then
        withCtrl s {c with pendingEvents := c.pendingEvents ++ [ev.data]}
      else s
    else s
  else s

def eventBlock (s : Kernel.Proofs.Checked.Ena.Step cfg m) (ev : ByteArray) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  let p := s.nic.ctrl.produced
  let dst := ringEntry (cfg.dmaBase + 0x7000) 16 64 p
  let cause := DmaCause.aenq p
  let a := putBytes s dst (ev.extract 0 4) cause
  let b := putBytes a (dst + 5) (ev.extract 5 64) cause
  putField b (dst + 4) 1 (field ev 4 1 / 2 * 2 + phase p 16) cause

def eventLink (ev : ByteArray) (up : Bool) : Bool :=
  if field ev 0 2 == 0 then field ev 16 4 % 2 == 1 else up

def eventCommit (s : Kernel.Proofs.Checked.Ena.Step cfg m) (ev : ByteArray) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  withCtrl (eventBlock s ev) (DmaRun.drained s.nic (eventLink ev s.nic.ctrl.link)).ctrl

def sendEvent (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  let c := s.nic.ctrl
  match c.pendingEvents with
  | data :: rest =>
    let ev := ByteArray.mk data
    let base := regWord cfg s.ram Reg.aenqBase 8
    let caps := regWord cfg s.ram Reg.aenqCaps 4
    let depth := caps % 65536
    if i.eventReady && ev.size == 64 && c.produced < c.credits &&
        caps / 65536 == 64 && ringValid cfg base depth 64 then
      let dst := ringEntry base depth 64 c.produced
      let cause := DmaCause.aenq c.produced
      let a := putBytes s dst (ev.extract 0 4) cause
      let b := putBytes a (dst + 5) (ev.extract 5 64) cause
      let t := putField b (dst + 4) 1 (field ev 4 1 / 2 * 2 + phase c.produced depth) cause
      withCtrl t {c with
        pendingEvents := rest, produced := c.produced + 1, link := eventLink ev c.link}
    else s
  | [] => s

def eventSuffix (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) := sendEvent (offerEvent s i) i

theorem control_split (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    serviceControl s i = eventSuffix (adminPhase (readPhase s i) i) i := by
  unfold serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i initial done send offer run old
  have last (a : Kernel.Proofs.Checked.Ena.Step cfg m) : send () a = sendEvent a i := by
    simp only [send,done,pure,sendEvent]
    cases a.nic.ctrl.pendingEvents <;> rfl
  have accept (a : Kernel.Proofs.Checked.Ena.Step cfg m) : offer () a = eventSuffix a i := by
    simp only [offer,eventSuffix,offerEvent,last]
    cases i.event with
    | none => rfl
    | some ev =>
      dsimp only
      split
      · split <;> rfl
      · rfl
  have execute (a : Kernel.Proofs.Checked.Ena.Step cfg m) : run () a = eventSuffix (adminPhase a i) i := by
    simp only [run,accept,adminPhase]
    cases a.nic.ctrl.adminTail with
    | none => rfl
    | some tail => cases i.adminReady <;> rfl
  simp only [initial,execute,readPhase]
  cases s.nic.ctrl.readRequest with
  | none => rfl
  | some request => cases i.readReady <;> rfl

theorem offerEvent_disabled (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (no : s.nic.ctrl.groups = 0 ∨ s.nic.ctrl.aenqConfigured = false) :
    offerEvent s i = s := by
  dsimp only [offerEvent]
  split
  · split
    · rename_i yes
      rcases no with groups|cold
      · simp only [groups,Nat.zero_and,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,
          ↓reduceIte]
      · simp only [cold,Bool.false_and,Bool.false_eq_true] at yes
    · rfl
  · rfl

theorem offerEvent_ram (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    (offerEvent s i).ram = s.ram := by
  dsimp only [offerEvent]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem sendEvent_cases (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (regs : AenqRegs cfg s.ram) :
    sendEvent s i = s ∨ ∃ data rest,
      s.nic.ctrl.pendingEvents = data :: rest ∧ data.size = 64 ∧ i.eventReady = true ∧
      s.nic.ctrl.produced < s.nic.ctrl.credits ∧ sendEvent s i = eventCommit s ⟨data⟩ := by
  dsimp only [sendEvent]
  split
  · rename_i data rest head
    split
    · rename_i valid
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
      refine .inr ⟨data,rest,head,valid.1.1.1.2,valid.1.1.1.1,valid.1.1.2,?_⟩
      unfold eventCommit DmaRun.drained
      rw [head,regs.base,regs.caps]
      rfl
    · exact .inl rfl
  · exact .inl rfl

end Kernel.Proofs.Direct.NicBar
