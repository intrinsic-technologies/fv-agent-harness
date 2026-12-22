import Kernel.Proofs.NicExecMacLoop
import Kernel.Proofs.NicExecCommandRun
import Kernel.Proofs.NicExecFeatureHistory
import Kernel.Proofs.NicBarPublished

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

structure Start (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs r : Regs) (i : Nat) (x : PlatformState) : Prop where
  caller : Queue.AtCaller w e sig b t regs 2 i x
  flag : NicBar.FlagZero (traceWith e sig b) i
  marks : NicAdmin.Submit.ClearFrom 2 x.cpu.external
  pc : x.cpu.RIP = 0x209a8e
  sp : x.cpu.GPR[4] = 0x123fd60
  bp : x.cpu.GPR[5] = 0x123fe80
  saved : NicAdmin.Attr.Saved r x.cpu.external
  outer : r[5] = 0x123ffd0
  r12 : x.cpu.GPR[12] = 0xb2d05e00
  bar : r[14] = 0xa8000040
  equal : MacCompare.Equal x.cpu.external
  frequency : NanoTime.mhz x.cpu.external ≠ 0
  early : NicAdmin.Early x.nic.dev
  produced : x.nic.dev.ctrl.produced = 0
  active : x.nic.dev.resetting = false
  reset : x.nic.dev.resetFinished = true
  enabled : x.nic.dev.ctrl.disabled = false
  head : x.nic.dev.adminHead = 2
  clean : x.nic.dev.ctrl.failed = false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i j : Nat} {b x y : PlatformState} {t : Nat} {regs r : Regs}

theorem Start.between (p : Start w e sig b t regs r i x) : Between 2 x.nic.dev :=
  Between.start p.caller.events.idle p.early.pool p.caller.rx.pending p.head p.clean
    ⟨p.reset,p.active,p.enabled,p.early.tx,p.early.rx,by intro; omega,by intro; omega,
      p.early.host (by rw [p.head]; decide) p.clean,p.early.openAQ,p.early.extra,
      fun _ => p.early.fresh,p.early.configured,by intro; omega,by intro; omega⟩

structure Get (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs r : Regs) (i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  sent : Features.Sent w e sig r 2 FlowCert.getGroupsReq i x j y
  caller : Queue.AtCaller w e sig b t regs 2 j y
  events : NicBar.ControlRun 0 false e sig i x j y
  ready : Ready 2 y
  freq : NanoTime.mhz y.cpu.external ≠ 0

theorem Start.enter (p : Start w e sig b t regs r i x) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 15 i x (Get w e sig b t regs r i x) := by
  apply (Features.getGroups (sig := sig) (i := i) hb.2.1 p.caller.ready
    p.pc p.sp p.bp p.saved p.caller.tail).weaken
  intro j y sent
  obtain ⟨caller,marks,_,events,_⟩ := sent.toSpanAt.advance hb p.caller p.marks
  have held := p.between.through p.caller.events.dma sent.path fun q => q.1.1.tracked.quiet.2.2
  have ready : Ready 2 y :=
    ⟨by decide,by decide,held,by intro; omega,by intro; omega,marks,
      caller.events,caller.admin,caller.aenq⟩
  have freq : NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external := by
    apply sent.frame.load
    refine ⟨by decide,by decide,fun a lo hi => ?_⟩
    refine ⟨Inputs.stable hb.1 (NanoTime.mhz_input.2.2 a lo hi),?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  exact ⟨sent,caller,events,ready,by rw [freq]; exact p.frequency⟩

theorem Start.run (p : Start w e sig b t regs r i x) (hb : Booted pin w e b) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x (fun k z =>
      ∃ j y, Get w e sig b t regs r i x j y ∧
        Returned w e sig 0x123fd58 0x123fde0 0x123fd60 0x209b05 2 j y k z) := by
  refine ((p.enter hb).plan.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩)).bind ?_
  intro j y req
  have run := req.ready.run (sig := sig) (i := j) (sp := 0x123fd58) (ptr := 0x123fde0)
    (ret := 0x209b05) (dst := 0x123fd60) hb.2.1 req.sent.call req.sent.si
    (by decide) req.sent.cx req.freq (by decide)
  exact run.weaken fun reply => ⟨j,y,req,reply⟩

end Kernel.Proofs.Direct.NicExec.Admin
