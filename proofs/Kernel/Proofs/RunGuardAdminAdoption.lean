import Kernel.Proofs.RunGuardHostAttributes
import Kernel.Proofs.NicExecQueueContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry KeyHandoff NicExec.AttrReturn

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {r : Regs}

theorem AdminPrefix.quiet (pre : AdminPrefix w e sig b i x) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (NicExec.Quiet w e sig)) i x j y) :
    AdminPrefix w e sig b j y := by
  obtain ⟨cov,atI,_⟩ := pre.ticks.traced (b₀ := b) rfl covered_zero
  have before := pre.before.through atI cov path
  have steps := path.map (Q := Assembly.Tick w e sig b) fun _ _ _ _ _ s => Assembly.Tick.nicQuiet s.1
  have obs := (steps.traced atI cov).2.2
  refine ⟨pre.ticks.trans steps,?_,?_,before⟩
  · exact extendStage hb pre.stage path before (fun t lo hi => (obs t lo hi).kernel)
      (fun step dma bar edge => ⟨step.1.staging hb.1 dma bar edge,Clean.quiet step.1⟩)
  · exact path.fold (fun _ v => WipeCpu b.cpu v.cpu) pre.cpu
      (fun _ _ _ _ prev _ step => prev.trans (.quiet step.1))

theorem AdminCaller.afterMac (h : AdminCaller w e sig b i x)
    (path : Span e sig (PC.protect (NicExec.Quiet w e sig)) i x j y)
    (ready : NicBar.Ready w e y) (fixed : Frame (nicFixed w) x.cpu.external y.cpu.external)
    (stack : Frame (Window 0x123ffa8 56) x.cpu.external y.cpu.external) :
    UserRun.TableFrame b y ∧ ∃ p q a t, Ramfs.Returned w e sig b p q a ∧ 62 ≤ t ∧
      t+10+Paging.cost ≤ q ∧ BeforeReport w e sig b t j y ∧ NicExec.Saved a.cpu.GPR y.cpu.external := by
  obtain ⟨p,q,a,t,ret,lo,hi,report,saved⟩ := h.caller
  have next := report.through (path.map fun _ _ _ _ _ s => s.1.beforeConsole) ready.toReady fixed
  exact ⟨h.tables.trans (fixed.mono fun _ => Gdt.fixed ready.cpu.world),
    p,q,a,t,ret,lo,hi,next,saved.frame stack⟩

theorem AdminCaller.rejectAttributes (h : AdminCaller w e sig b i x)
    (hb : Booted pin w e b) (pre : AdminPrefix w e sig b i x)
    (cur : RunMac.Cursor w e sig b i x) (recover : NicAdmin.Mac.Recovering x)
    (pc : x.cpu.RIP = 0x209c19) (sp : x.cpu.GPR[4] = 0x123fd60)
    (zero : x.cpu.GPR[14] = 0) (saved : NicAdmin.Attr.Saved r x.cpu.external)
    (tail : memLoad x.cpu.external 0x62a9e0 16 = 2) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (Assembly.Slice.AtAdminReport w e sig b) := by
  have exit := epilogue (sig := sig) (i := i) hb.2.1 h.ready pc sp saved
  have result : x.cpu.GPR[14].setWidth 32 = 0 :=
    (congrArg (fun v : BitVec 64 => v.setWidth 32) zero).trans rfl
  rw [result] at exit
  have down := exit.bind (m := 2) fun {_ _} out => out.down hb.2.1
  apply (down.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ s => Assembly.Tick.nicGuarded s.1)).bind
  intro j y out
  obtain ⟨recov,cursor,_⟩ := out.silent recover h.ready.dma cur
  have path := out.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  have fixed : Frame (AdminFixed w) x.cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => (hp.bounds hb.1).1.1
  have caller := h.read path out.ready out.fields fixed
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (out.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans tail
  exact caller.offline hb (pre.read hb path) cursor recov out.pc out.sp (by rw [now]; decide)

end Kernel.Proofs.Direct.RunGuardCold
