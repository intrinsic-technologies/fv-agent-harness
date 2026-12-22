import Kernel.Proofs.FlowCertTransportEarlyPublish
import Kernel.Proofs.FlowCertTransportEarlyShutdown

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkRoute
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r : Regs}

theorem linkOfflineKept (hb : Booted pin w e b) (ready : NicBar.Ready w e x)
    (rx : RunService.BootRx e sig b i x) (tx : EgressRun.BeforeTx e sig b i x)
    (zero : FlagZero (traceWith e sig b) i) (pc : x.cpu.RIP = 0x208ed0)
    (sp : x.cpu.GPR[4] = 0x123fe90) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (LinkRoute.End w e sig b r i x) := by
  have flag := zero i (Nat.le_refl _)
  rw [tx.state] at flag
  have down : memLoad x.cpu.external 0x62a9d8 32 = 0 :=
    (NicExec.flagLoad _).trans (congrArg UInt32.toBitVec flag)
  have route := offlineTraceKept hb.2.1 hb tx ready pc sp down nz saved bound
  have proof := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x)
    route (.zero _ _) (fun edge chk prior =>
      ⟨(Assembly.Tick.nicShutdown (b := b) chk.logged.1).replay,prior.snoc edge chk.logged⟩)
  apply (proof.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ chk => chk.1.relabel (.nicShutdown chk.1.logged.1))).weaken
  rintro j y ⟨⟨str,out,reset,_⟩,path⟩
  exact ⟨⟨path.map (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩),str,out.frame⟩,
    false,x,_,out,.offline (DmaRun.unused_reset (rx.active.scheduled.through path) out.before reset)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem onlineJumpGuard {x : View} (pc : x.pc = 0x209411) :
    Guard 1 x (fun y => y = {x with pc := 0x208ed0}) := by
  have jump : (0x209411 : Addr) + 5 + (0xfffffaba#32).signExtend 64 = 0x208ed0 := by
    decide +kernel
  refine .issue ⟨NicAdmin.ip209411,by decide,by decide⟩ pc ?_ (fun _ => .nil) fun _ => ?_
  · change (x.pc + 5 + (0xfffffaba#32).signExtend 64).toNat < 2^30
    rw [pc,jump]
    decide
  · change Guard 0 {x with pc := x.pc + 5 + (0xfffffaba#32).signExtend 64} _
    rw [pc,jump]
    exact .done rfl

theorem onlineBranchKept (he : EnvValid c6iMetalLayout e) (live : Live.Ready w e x)
    (pc : x.cpu.RIP = 0x209411) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 1 i x
      (fun _ y => StringStep x y ∧ Live.Ready w e y ∧ y.cpu.RIP = 0x208ed0 ∧
        y.cpu.GPR = x.cpu.GPR ∧ Frame (Resume.StableByte w) x.cpu.external y.cpu.external) := by
  have cert := onlineJumpGuard (x := view x) pc
  have keep : Guard 1 (view x) (LoaderBoundary.KeepsDirection (view x)
      (fun y => y = {view x with pc := 0x208ed0})) :=
    cert.weaken (fun y eq => ⟨eq,by subst y; rfl⟩)
  apply (guarded he live keep).weaken
  rintro _ _ ⟨fields,ready,_,rfl,mt,frame⟩
  exact ⟨fields,ready,mt.pc,mt.regs,frame⟩

theorem linkReportUpKept (hb : Booted pin w e b) (pre : DmaRun.ReadyBoot e sig b i x)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i true)
    (live : Live.Ready w e x) (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 5 i x
      (LinkRoute.End w e sig b r i x) := by
  have raised := status.published.1
  rw [pre.tx.state] at raised
  have up : memLoad x.cpu.external 0x62a9d8 32 ≠ 0 := by
    rw [NicExec.flagLoad,raised]
    decide
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.reportUp (x := view x) pc sp up
  have route := reportPlanKept (i := i) (sig := sig) hb.2.1 live cert
  apply ((pcHistory route).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ q => q.relabel (.nicGuarded q.logged.1))).weaken
  rintro j y ⟨path,_,fields,entry⟩
  have calls : Span e sig (NicExec.Guarded w e sig) i x j y := path.map fun _ _ _ _ _ q => q.1
  have active := status.through pre.tx.state pre.tx.cover live.dma calls
    (fun _ _ _ _ _ q => Console.quiet_bar q.1) entry.flag
  have out := entry.finish (b := x) hb pre.tx calls active saved bound (.refl _)
  refine ⟨⟨path.map (fun _ _ _ _ _ q => ⟨.guarded q.1,q.2⟩),fields,out.frame⟩,
    true,x,5,out,.online (pre.quiet hb (calls.map fun _ _ _ _ _ q => q.1) (entry.frame.mono ?_))⟩
  intro p hp
  refine ⟨Inputs.stable hb.1 (RunService.counter_input hp),?_⟩
  unfold RunService.CounterBytes Window at hp
  unfold NicExec.ReportOutside Window
  omega

theorem linkJumpKept (hb : Booted pin w e b) (pre : DmaRun.ReadyBoot e sig b i x)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i true)
    (live : Live.Ready w e x) (pc : x.cpu.RIP = 0x209411) (sp : x.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 6 i x
      (LinkRoute.End w e sig b r i x) := by
  have jump := onlineBranchKept (sig := sig) (i := i) hb.2.1 live pc
  refine ((pcHistory jump).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ q => q.relabel (.nicGuarded q.logged.1))).bind (m := 5) ?_
  rintro k a ⟨path,_,str,ready,ip,regs,fr⟩
  obtain ⟨next,ok⟩ := pre.guarded hb status (path.map fun _ _ _ _ _ q => q.1) fr
  have stack := saved.frame (fr.mono fun _ hp => (NicExec.reportKept hb.1 (.inl hp)).1.1)
  have data : Frame Console.Report.NicFields x.cpu.external a.cpu.external :=
    fr.mono fun p hp => (Console.Report.fieldsStable hb.1 p hp).1
  have count : memLoad a.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 :=
    data.load (n := 16) (Console.Report.fieldsArea.sub 26 2 (by decide))
  apply (linkReportUpKept hb next ok ready ip (by rw [regs,sp]) stack (by rw [count]; exact bound)).weaken
  intro j y out
  exact LinkRoute.End.prepend ⟨path.map (fun _ _ _ _ _ q => ⟨.guarded q.1,q.2⟩),str,
    fr.mono fun _ hp => hp.1⟩ out

end Kernel.Proofs.Direct.NetRun.Early
