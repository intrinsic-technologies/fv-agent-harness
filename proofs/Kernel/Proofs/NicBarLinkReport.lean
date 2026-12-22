import Kernel.Proofs.NicBarLinkPath
import Kernel.Proofs.NicBarDisableBranch
import Kernel.Proofs.DmaRunJump
import Kernel.Proofs.NicExecOnline

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {r : Regs}

theorem offline (hb : Booted pin w e b) (ready : Ready w e x)
    (rx : RunService.BootRx e sig b i x) (tx : EgressRun.BeforeTx e sig b i x)
    (zero : FlagZero (traceWith e sig b) i) (pc : x.cpu.RIP = 0x208ed0)
    (sp : x.cpu.GPR[4] = 0x123fe90) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x (End w e sig b r i x) := by
  have flag := zero i (Nat.le_refl _)
  rw [tx.state] at flag
  have down : memLoad x.cpu.external 0x62a9d8 32 = 0 :=
    (NicExec.flagLoad _).trans (congrArg UInt32.toBitVec flag)
  have route := NicExec.reportOfflineTrace hb.2.1 hb tx ready pc sp down nz saved bound
  have proof := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x)
    route (.zero _ _) (fun edge chk prior =>
      ⟨(Assembly.Tick.nicShutdown (b := b) chk.1).replay,prior.snoc edge chk⟩)
  apply (proof.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ chk => ⟨.nicShutdown chk.1.1,chk.1.2⟩)).weaken
  rintro j y ⟨⟨str,out,reset,_⟩,path⟩
  exact ⟨⟨path.map (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩),str,out.frame⟩,
    false,x,_,out,.offline (DmaRun.unused_reset (rx.active.scheduled.through path) out.before reset)⟩

theorem reportUp (hb : Booted pin w e b) (pre : DmaRun.ReadyBoot e sig b i x)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i true)
    (live : Live.Ready w e x) (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 5 i x
      (End w e sig b r i x) := by
  have raised := status.published.1
  rw [pre.tx.state] at raised
  have up : memLoad x.cpu.external 0x62a9d8 32 ≠ 0 := by
    rw [NicExec.flagLoad,raised]
    decide
  have cert := LoaderBoundary.Direction.Checked.NicExec.reportUp (x := view x) pc sp up
  have route := NicExec.reportPlanPC (i := i) (sig := sig) hb.2.1 live cert
  apply (route.history.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ q => ⟨.nicGuarded q.1,q.2⟩)).weaken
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

theorem onlineJump (hb : Booted pin w e b) (pre : DmaRun.ReadyBoot e sig b i x)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i true)
    (live : Live.Ready w e x) (pc : x.cpu.RIP = 0x209411) (sp : x.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 6 i x
      (End w e sig b r i x) := by
  have jump := NicExec.onlineBranch (sig := sig) (i := i) hb.2.1 live pc
  refine (jump.history.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ q => ⟨.nicGuarded q.1,q.2⟩)).bind (m := 5) ?_
  rintro k a ⟨path,_,str,ready,ip,regs,fr⟩
  obtain ⟨next,ok⟩ := pre.guarded hb status (path.map fun _ _ _ _ _ q => q.1) fr
  have stack := saved.frame (fr.mono fun _ hp => (NicExec.reportKept hb.1 (.inl hp)).1.1)
  have data : Frame Console.Report.NicFields x.cpu.external a.cpu.external :=
    fr.mono fun p hp => (Console.Report.fieldsStable hb.1 p hp).1
  have count : memLoad a.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 :=
    data.load (n := 16) (Console.Report.fieldsArea.sub 26 2 (by decide))
  apply (reportUp hb next ok ready ip (by rw [regs,sp]) stack (by rw [count]; exact bound)).weaken
  intro j y out
  exact End.prepend ⟨path.map (fun _ _ _ _ _ q => ⟨.guarded q.1,q.2⟩),str,
    fr.mono fun _ hp => hp.1⟩ out

end Kernel.Proofs.Direct.NicBar.LinkRoute
