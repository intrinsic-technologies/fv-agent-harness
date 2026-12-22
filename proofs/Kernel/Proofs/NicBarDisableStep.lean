import Kernel.Proofs.NicBarDisableAction
import Kernel.Proofs.NicAdminWire
import Kernel.Proofs.FlowCertAdminHandle
import Kernel.Proofs.EgressRunRegisters

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open FlowCert (disableBytes armAdmin)
open NicAdmin (wire AqBytes)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Effect (h : Nat) (up : Bool) (x y : PlatformState) (o : StepObs) : Prop where
  action : Action y.nic.dev
  ring : EventRing y.nic.dev y.cpu.external h up
  trace : EventTrace x y o
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits

variable {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k h : Nat} {up : Bool} {o : StepObs} {m : Ram}

theorem Request.edgeOfQueue (pre : Request x.nic.dev)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (posted : x.nic.dev.rx.map (·.posted) = some 32)
    (prog : RxPost.Programmed x.nic.dev)
    (ring : EventRing x.nic.dev x.cpu.external h up)
    (edge : Edge e sig k x y o) (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (s : Kernel.Proofs.Checked.Ena.Step x.nic.cfg m)
    (handled : o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m) = s)
    (armed : s.nic = armAdmin x.nic.dev 11)
    (regs : AdminRegs x.nic.cfg s.ram) (bytes : AqBytes s.ram 10 (wire 10 disableBytes))
    (aenq : AenqRegs x.nic.cfg s.ram)
    (page : Frame EventPage x.cpu.external s.ram) (log : Dma.aenqWrites s.journal = []) :
    Effect h up x y o := by
  let i := e.nicInput (raiseSignal (sig k) x).stepNum
  let a := adminPhase (readPhase s i) i
  let t := eventSuffix a i
  have req : Request s.nic := by
    rw [armed]
    exact ⟨pre.read,pre.tail,pre.pending,pre.tx,pre.head,pre.reset,pre.clean,pre.was,pre.openAQ⟩
  have queue : s.nic.rx.map (·.posted) = some 32 := by
    rw [armed]
    exact posted
  obtain ⟨action,notice⟩ := req.service s i dma (by rw [armed]; rfl) queue regs bytes
  have prod : s.nic.ctrl.produced = x.nic.dev.ctrl.produced := by rw [armed]; rfl
  have link : s.nic.ctrl.link = x.nic.dev.ctrl.link := by rw [armed]; rfl
  have credits : s.nic.ctrl.credits = x.nic.dev.ctrl.credits := by rw [armed]; rfl
  have before : EventRing s.nic s.ram h up :=
    ring.transport prod credits (by rw [armed]; rfl) link page
  have current : AenqRegs x.nic.cfg a.ram :=
    aenq.keep (notice.bar.mono fun _ hp => EgressRun.config_rest _ hp)
  have suffix : EventResult a t h up := (notice.ring before).suffix a i dma current
  have input : RxPost.Programmed s.nic := by
    rw [armed]
    exact prog.keep rfl rfl
  have handledRx : RxPost.Programmed a.nic :=
    req.serviceRx s i dma (by rw [armed]; rfl) queue regs bytes input
  have target : RxPost.Programmed t.nic :=
    handledRx.keep (by rw [suffix.nic]) (by rw [suffix.nic])
  have post := action.keep suffix.same
  have tail : ControlTail t y o := by
    have raised := (raised_fields (sig k) x).1
    have ctrl := control_tail edge ret (by rw [raised]; exact dma)
    rw [raised,handled,control_split] at ctrl
    exact ctrl post.quiet.1 post.quiet.2 (.inl target)
  have same : persistent y.nic.dev = persistent t.nic := by
    have core := congrArg persistent tail.dev.same
    exact core
  refine ⟨post.keep same,tail.ring suffix.ring,
    tail.trace (eventSuffix_edge a i dma current) (notice.log.trans log) (notice.produced.trans prod)
      (notice.link.trans link) (page.trans notice.events),?_⟩
  have unchanged : y.nic.dev.ctrl.credits = a.nic.ctrl.credits :=
    (congrArg (fun d => d.ctrl.credits) tail.dev.same).trans
      (congrArg (fun d => d.ctrl.credits) suffix.nic)
  exact unchanged.trans (notice.credits.trans credits)

theorem Request.bellOfQueue (pre : Request x.nic.dev)
    (active : x.nic.dev.resetting = false)
    (posted : x.nic.dev.rx.map (·.posted) = some 32) (state : EventState h up x)
    (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (event : o.mmioWrites = [⟨Reg.aqDb,11⟩])
    (cpu : Frame ControlMem x.cpu.external m)
    (regs : AdminRegs x.nic.cfg x.cpu.external)
    (bytes : AqBytes m 10 (wire 10 disableBytes)) : Effect h up x y o := by
  let s := beginStep x.nic.cfg x.nic.dev m
  let a := handle s ⟨Reg.aqDb,11⟩
  obtain ⟨armed,admin⟩ := FlowCert.adminHandle s 11 active state.idle.admin
    (regs.keep (cpu.mono fun _ => Or.inl)) pre.openAQ
  have fr : Frame ControlMem m a.ram := by
    unfold a
    rw [FlowCert.adminCapture s 11 active state.idle.admin pre.openAQ]
    exact control_write s _ (off := Reg.aqDb) (by unfold OtherWord; decide)
  have log : Dma.aenqWrites a.journal = [] := by
    unfold a
    rw [FlowCert.adminCapture s 11 active state.idle.admin pre.openAQ]
    exact ack_log s (off := Reg.aqDb) (by decide) sentinel.toNat
  refine pre.edgeOfQueue state.dma posted state.programmed state.ring edge ret a
    (by rw [event]; rfl) armed admin (bytes.frame (by decide) ?_)
    (state.aenq.keep ((cpu.trans fr).mono fun _ => Or.inl))
    ((cpu.trans fr).mono fun _ hp => .inr (.inr hp)) log
  intro p hp
  refine fr p (.inr (.inl ?_))
  change 0x1601000 ≤ p.toNat ∧ p.toNat < 0x1601000+2048 at hp
  unfold Window
  omega

theorem Request.pollOfQueue (pre : Request x.nic.dev)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (posted : x.nic.dev.rx.map (·.posted) = some 32)
    (prog : RxPost.Programmed x.nic.dev) (ring : EventRing x.nic.dev x.cpu.external h up)
    (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (quiet : o.mmioWrites = []) (mem : Frame ControlMem x.cpu.external m)
    (pending : x.nic.dev.ctrl.adminTail = some 11)
    (regs : AdminRegs x.nic.cfg x.cpu.external) (aenq : AenqRegs x.nic.cfg x.cpu.external)
    (bytes : AqBytes x.cpu.external 10 (wire 10 disableBytes)) : Effect h up x y o := by
  have arm : x.nic.dev = armAdmin x.nic.dev 11 := by
    unfold armAdmin
    rw [← pending]
  refine pre.edgeOfQueue dma posted prog ring edge ret (beginStep x.nic.cfg x.nic.dev m)
    (by rw [quiet,List.foldl_nil]) arm (regs.keep (mem.mono fun _ => Or.inl))
    (bytes.frame (by decide) ?_) (aenq.keep (mem.mono fun _ => Or.inl))
    (mem.mono fun _ hp => .inr (.inr hp)) rfl
  intro p hp
  refine mem p (.inr (.inl ?_))
  change 0x1601000 ≤ p.toNat ∧ p.toNat < 0x1601000+2048 at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.NicBar.LinkDisable
