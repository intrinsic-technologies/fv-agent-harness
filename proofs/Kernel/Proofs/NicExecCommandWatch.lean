import Kernel.Proofs.NicExecCommandService
import Kernel.Proofs.NicExecNoBuffers
import Kernel.Proofs.NicAdminWire
import Kernel.Proofs.FlowCertAdminQuiet

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {o : StepObs} {h k : Nat}

theorem tick (edge : Edge e sig k x y o)
    (retired : retiredMemory e (raiseSignal (sig k) x) = some m)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step x.nic.cfg m)
    (handled : o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m) = s)
    (ring : EventRing s.nic s.ram 0 false)
    (produce : s.nic.ctrl.produced = x.nic.dev.ctrl.produced)
    (link : s.nic.ctrl.link = x.nic.dev.ctrl.link)
    (page : Frame EventPage x.cpu.external s.ram) (log : Dma.aenqWrites s.journal = [])
    (regs : AdminRegs x.nic.cfg s.ram) (aenq : AenqRegs x.nic.cfg s.ram)
    (lo : 2 ≤ h) (hi : h < 10)
    (q : Tracking h s.nic s.ram) (credit : h = 4 → s.nic.ctrl.credits = 16)
    (bytes : AqBytes s.ram h (wire h (request h))) (zero : h = 9 → RssZero s.ram) :
    Tracking h y.nic.dev y.cpu.external ∧ EventRing y.nic.dev y.cpu.external 0 false ∧
      y.nic.dev.ctrl.credits = s.nic.ctrl.credits ∧ EventTrace x y o := by
  let i := e.nicInput (raiseSignal (sig k) x).stepNum
  let u := NicBar.adminPhase s i
  obtain ⟨sent,record⟩ := q.phase i dma regs lo hi credit bytes zero
  have programmed : AenqRegs x.nic.cfg u.ram :=
    aenq.keep (record.bar.mono fun _ hp => EgressRun.config_rest _ hp)
  have suffix := (record.ring ring).suffix u i dma programmed
  have after := sent.suffix suffix
  obtain ⟨tail,same⟩ := controlExact edge retired dma s handled q.inactive.read after.inactive
  have kept : Frame (Window enaAcqBase 2048) (eventSuffix u i).ram y.cpu.external :=
    tail.frame.mono fun _ hp => Or.imp id Or.inl (acqMem hp)
  refine ⟨same.symm ▸ after.frame kept,tail.ring suffix.ring,?_,?_⟩
  · exact (congrArg (fun d => d.ctrl.credits) same).trans
      ((congrArg (fun d => d.ctrl.credits) suffix.nic).trans record.credits)
  · exact tail.trace (eventSuffix_edge u i dma programmed) (record.log.trans log)
      (record.produced.trans produce) (record.link.trans link) (page.trans record.events)

structure Watching (h : Nat) (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  lo : 2 ≤ h
  hi : h < 10
  admin : AdminRegs x.nic.cfg x.cpu.external
  aenq : AenqRegs x.nic.cfg x.cpu.external
  ring : EventRing x.nic.dev x.cpu.external 0 false
  requestBytes : AqBytes x.cpu.external h (wire h (request h))
  zero : h = 9 → RssZero x.cpu.external
  credit : h = 4 → x.nic.dev.ctrl.credits = 16
  state : Tracking h x.nic.dev x.cpu.external

theorem Watching.noBuffers (p : Watching h x) : NoBuffers x :=
  let q := p.state.inactive
  ⟨p.dma,q.pool,q.receive,p.admin,p.aenq,q.read,q.tail,q.pending⟩

theorem rssKeep (zero : RssZero m) (fr : Frame AdminInput m n) : RssZero n := by
  intro j hj
  refine (fr _ (.inr (.inl ?_))).trans (zero j hj)
  unfold Window
  rw [addr_sum _ _ (by simp; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem Watching.service (p : Watching h x) (edge : Edge e sig k x y o)
    (cpu : retiredMemory e (raiseSignal (sig k) x) = some m)
    (quiet : o.mmioWrites = []) (keep : Frame ControlMem x.cpu.external m)
    (data : Frame AdminInput x.cpu.external m) :
    Watching h y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits ∧ EventTrace x y o := by
  have aq : Frame (Window enaAcqBase 2048) x.cpu.external m :=
    keep.mono fun _ hp => Or.imp id Or.inl (acqMem hp)
  have bar : Frame ConfigBytes x.cpu.external m := keep.mono fun _ hp => .inl hp
  have page : Frame EventPage x.cpu.external m := keep.mono fun _ hp => .inr (.inr hp)
  have low : h < 32 := Nat.lt_trans p.hi (by decide)
  obtain ⟨out,ring,paid,trace⟩ := tick edge cpu p.dma (beginStep x.nic.cfg x.nic.dev m)
    (by rw [quiet,List.foldl_nil]) (p.ring.frame page) rfl rfl page rfl
    (p.admin.keep bar) (p.aenq.keep bar) p.lo p.hi (p.state.frame aq) p.credit
    (p.requestBytes.frame low (data.mono fun _ hp => .inl hp)) (fun eq => rssKeep (p.zero eq) data)
  have guard : CommandEdge e sig k x y o := ⟨.quiet quiet,m,cpu,bar⟩
  have config := guard.registers.frame edge
  have inputs : Frame AdminInput x.cpu.external y.cpu.external := by
    obtain ⟨t,bus,_⟩ := retired_iff.mp edge
    have svc := (p.noBuffers.edge edge guard).2.2 t bus
    rw [Option.some.inj (bus.ram.symm.trans cpu)] at svc
    refine data.trans (svc.mono ?_)
    intro a hit
    unfold AdminInput Window at hit
    unfold PrePostByte DmaRun.BarStore DmaRun.ControlStore
    omega
  have cfgEq := edge.timing.2.2.1
  refine ⟨⟨by rw [cfgEq,p.dma],p.lo,p.hi,?_,?_,ring,
    p.requestBytes.frame low (inputs.mono fun _ hp => .inl hp),
    fun eq => rssKeep (p.zero eq) inputs,fun eq => paid.trans (p.credit eq),out⟩,paid,trace⟩
  · rw [cfgEq]
    exact p.admin.keep config
  · rw [cfgEq]
    exact p.aenq.keep config

end Kernel.Proofs.Direct.NicExec.Admin
