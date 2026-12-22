import Kernel.Proofs.NicBarControlTail
import Kernel.Proofs.NicBarEventService

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

def adminMemory (p : Addr) : Prop := ConfigBytes p ∨ Window 0x1601000 0x1800 p

def persistent (d : Ena.Device) : Ena.Device :=
  let a := DmaRun.core d
  {a with ctrl := {a.ctrl with credits := 0, produced := 0, pendingEvents := [], link := false}}

structure EventState (h : Nat) (up : Bool) (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  idle : DmaRun.BootIdle x.nic.dev
  ring : EventRing x.nic.dev x.cpu.external h up
  aenq : AenqRegs x.nic.cfg x.cpu.external
  programmed : RxPost.Programmed x.nic.dev

structure ControlStep (h : Nat) (up : Bool) (x y : PlatformState) (o : StepObs) : Prop where
  state : EventState h up y
  cfg : y.nic.cfg = x.nic.cfg
  same : persistent y.nic.dev = persistent x.nic.dev
  mem : Frame adminMemory x.cpu.external y.cpu.external
  trace : EventTrace x y o
  tx : o.txFrames = []
  suffix : x.nic.dev.ctrl.groups = 0 → DmaRun.EventSuffix x.nic.dev y.nic.dev

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {x y : PlatformState} {o : StepObs}
  {e : PlatformEnv} {sig : SignalSchedule} {h k : Nat} {up : Bool}

theorem keepIdle {d z : Ena.Device} (idle : DmaRun.BootIdle d)
    (same : persistent z = persistent d) : DmaRun.BootIdle z :=
  ⟨(congrArg (fun a => a.ctrl.readRequest) same).trans idle.read,
    (congrArg (fun a => a.ctrl.adminTail) same).trans idle.admin,
    (congrArg (fun a => a.ctrl.txTail) same).trans idle.tail,
    (congrArg (fun a => a.ctrl.txPending) same).trans idle.pending⟩

theorem ack_log (s : Kernel.Proofs.Checked.Ena.Step cfg m) {off : Nat} (ok : off+4 ≤ barSize) (v : Nat) :
    Dma.aenqWrites (setReg s off v).journal = Dma.aenqWrites s.journal := by
  have stores := DmaRun.stored_field s (a := cfg.mmioBase.toNat + off) (n := 4) v .other
    (fun j hj => by rw [Nat.add_assoc]; exact DmaRun.target_bar (by omega))
  obtain ⟨ws,log,_,tag⟩ := stores.log
  have none : Dma.aenqWrites ws = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw
    rw [tag w hw]
    exact Bool.false_ne_true
  unfold setReg
  rw [log,Dma.aenqWrites,List.filter_append]
  exact (congrArg (Dma.aenqWrites s.journal ++ ·) none).trans (List.append_nil _)

theorem EventResult.kept (r : EventResult s t h up) :
    Frame adminMemory s.ram t.ram := by
  apply r.frame.mono
  intro a ha
  unfold adminMemory ConfigBytes Window at ha
  unfold EventPage Window
  omega

theorem EventResult.same (r : EventResult s t h up) : persistent t.nic = persistent s.nic := by
  have eq := congrArg persistent r.nic
  exact eq

theorem EventState.step (start : EventState h up x) (edge : Edge e sig k x y o)
    (retired : retiredMemory e (raiseSignal (sig k) x) = some m)
    (s : Kernel.Proofs.Checked.Ena.Step x.nic.cfg m)
    (handled : o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m) = s)
    (same : persistent s.nic = persistent x.nic.dev)
    (produced : s.nic.ctrl.produced = x.nic.dev.ctrl.produced)
    (link : s.nic.ctrl.link = x.nic.dev.ctrl.link)
    (pending : s.nic.ctrl.pendingEvents = x.nic.dev.ctrl.pendingEvents)
    (paid : x.nic.dev.ctrl.produced + x.nic.dev.ctrl.pendingEvents.length ≤ s.nic.ctrl.credits)
    (room : s.nic.ctrl.credits ≤ h+16)
    (log : Dma.aenqWrites s.journal = [])
    (mem : Frame ControlMem x.cpu.external s.ram) (prog : RxPost.Programmed s.nic) :
    ControlStep h up x y o ∧ y.nic.dev.ctrl.credits = s.nic.ctrl.credits := by
  let i := e.nicInput (raiseSignal (sig k) x).stepNum
  let t := eventSuffix s i
  have idle : DmaRun.BootIdle s.nic := keepIdle start.idle same
  have page : Frame EventPage x.cpu.external s.ram := mem.mono fun _ hp => .inr (.inr hp)
  have ring : EventRing s.nic s.ram h up :=
    start.ring.carry produced link (by rw [pending]; exact paid) room
      (by rw [pending]; exact start.ring.pending) page
  have regs := start.aenq.keep (mem.mono fun _ => Or.inl)
  have suffix : EventResult s t h up := ring.suffix s i start.dma regs
  have target : RxPost.Programmed t.nic :=
    prog.keep (by rw [suffix.nic]) (by rw [suffix.nic])
  have after : DmaRun.BootIdle t.nic := keepIdle idle suffix.same
  have tail : ControlTail t y o := by
    have raised := (raised_fields (sig k) x).1
    have ctrl := control_tail edge retired (by rw [raised]; exact start.dma)
    rw [raised,handled,control_split] at ctrl
    have rd : readPhase s i = s := by simp only [readPhase,idle.read]
    have aq : adminPhase s i = s := by simp only [adminPhase,idle.admin]
    rw [rd,aq] at ctrl
    exact ctrl after.tail after.pending (.inl target)
  have sub : ∀ p, adminMemory p → ControlMem p :=
    fun _ hp => Or.imp id Or.inl hp
  have held : persistent y.nic.dev = persistent t.nic := by
    have eq := congrArg persistent tail.dev.same
    exact eq
  have trace := tail.trace (eventSuffix_edge s i start.dma regs) log produced link page
  have suffixAfter (off : x.nic.dev.ctrl.groups = 0) :
      DmaRun.EventSuffix x.nic.dev y.nic.dev := by
    have groups : s.nic.ctrl.groups = 0 :=
      (congrArg (fun d => d.ctrl.groups) same).trans off
    have phase : DmaRun.EventPhase s t i := by
      unfold t eventSuffix
      rw [offerEvent_disabled s i (.inl groups)]
      exact DmaRun.send_event s i start.dma regs
    have tick := (phase.result log).frame tail.dev tail.log
    unfold DmaRun.EventSuffix
    rw [← pending,← produced]
    exact tick.suffix
  exact ⟨⟨⟨by rw [tail.cfg]; exact start.dma,after.frame tail.dev,tail.ring suffix.ring,
    tail.aenq (regs.keep (suffix.kept.mono fun _ => Or.inl)),tail.programmed target⟩,
    tail.cfg,held.trans (suffix.same.trans same),
    ((mem.mono sub).trans suffix.kept).trans (tail.frame.mono sub),trace,tail.tx,suffixAfter⟩,
    (congrArg (fun z => z.ctrl.credits) tail.dev.same).trans
      (congrArg (fun z => z.ctrl.credits) suffix.nic)⟩

theorem EventState.quiet (start : EventState h up x) (edge : Edge e sig k x y o)
    (retired : retiredMemory e (raiseSignal (sig k) x) = some m)
    (events : o.mmioWrites = []) (mem : Frame ControlMem x.cpu.external m) :
    ControlStep h up x y o ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits :=
  start.step edge retired (beginStep x.nic.cfg x.nic.dev m)
    (by rw [events,List.foldl_nil]) rfl rfl rfl rfl start.ring.reserved start.ring.room rfl mem
    start.programmed

end Kernel.Proofs.Direct.NicBar
