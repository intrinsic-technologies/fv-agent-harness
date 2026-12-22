import Kernel.Proofs.RunServiceLink
import Kernel.Proofs.NicBarLinkRss
import Kernel.Proofs.NicBarLinkLast
import Kernel.Proofs.NicBarEmptyPlan
import Kernel.Proofs.EgressRunCqBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j : Nat} {pc next : Addr} {op : Form}
  {src : NicBar.Source}

abbrev LinkScanCheck (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => Preserves e sig k x y o ∧ EgressRun.CqCpu e sig k x

theorem BootRx.quietSpanQ (a : BootRx e sig b k x)
    (path : Span e sig (NicExec.Quiet w e sig) k x j y) :
    Span e sig (LinkScanCheck e sig) k x j y := by
  obtain ⟨_,run⟩ := a.active
  have proof := path.fold (fun i z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      Span e sig (LinkScanCheck e sig) k x i z)
    ⟨run.dma,.zero _ _⟩ fun _ _ _ _ prev step q =>
      ⟨by rw [step.timing.2.2.1,prev.1],
        prev.2.snoc step ⟨Preserves.quiet q prev.1,EgressRun.CqCpu.quiet q prev.1⟩⟩
  exact proof.2

theorem BootRx.loadSpanQ (a : BootRx e sig b k x) (out : NicAdmin.LoadResult w e sig pc op k x j y) :
    Span e sig (LinkScanCheck e sig) k x j y := by
  obtain ⟨i,u,o,rfl,path,_,_,step⟩ := out.last
  have quiet := path.map fun _ _ _ _ _ pause => pause.quiet
  have pre1 := a.quietSpanQ quiet
  obtain ⟨_,run⟩ := a.active
  obtain ⟨⟨_,pre⟩,_⟩ := run.follow quiet
  have keep := pre.toScheduled.idle step.edge step.retired (.refl _) (.refl _)
  exact pre1.snoc step.edge ⟨keep,_,step.retired,.refl _⟩

theorem BootRx.aenqSpanQ (a : BootRx e sig b k x)
    (out : NicBar.Result w e sig next Reg.aenqHead src k x j y) :
    Span e sig (LinkScanCheck e sig) k x j y := by
  obtain ⟨i,u,o,rfl,path,_,_,edge,step⟩ := out.last
  have quiet := path.map fun _ _ _ _ _ irq => irq.quiet
  have pre1 := a.quietSpanQ quiet
  obtain ⟨_,run⟩ := a.active
  obtain ⟨⟨_,pre⟩,_⟩ := run.follow quiet
  have keep := pre.toScheduled.trigger edge step.ram (by decide) (by decide)
  exact pre1.snoc edge ⟨keep,EgressRun.CqCpu.bar step (by decide)⟩

end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem GroupSpan.queueSpan {i j : Nat} {x y : PlatformState} (post : GroupSpan w e sig i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y :=
  rx.quietSpanQ post.path

theorem LinkPoll.Part.queueSpan {i j : Nat} {x y : PlatformState} (part : LinkPoll.Part w e sig i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y :=
  rx.quietSpanQ part.path

theorem LinkPoll.Retried.queueSpan {n i j : Nat} {x y : PlatformState}
    (out : LinkPoll.Retried w e sig n i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y :=
  rx.quietSpanQ out.path

theorem Header.Owner.queueSpan {p : Addr} {op : UInt8} {h i j : Nat} {up : Bool} {x y : PlatformState}
    (out : Header.Owner w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y := by
  obtain ⟨_,_,before,read⟩ := out.path
  exact (before.queueSpan rx).trans ((before.rx rx).loadSpanQ read)

theorem Header.GroupRead.queueSpan {p : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
    {x y : PlatformState} (out : Header.GroupRead w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y := by
  obtain ⟨_,_,before,read⟩ := out.path
  exact (before.queueSpan rx).trans ((before.rx rx).loadSpanQ read)

theorem Header.Probe.queueSpan {p : Addr} {op : UInt8} {h i j : Nat} {up : Bool} {x y : PlatformState}
    (out : Header.Probe w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y := by
  obtain ⟨_,_,before,last⟩ := out.history
  exact (before.queueSpan rx).trans (last.toGroupSpan.queueSpan (before.rx rx))

theorem PayloadPass.queueSpan {pc more : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
    {x y : PlatformState} (pass : PayloadPass w e sig pc more op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y := by
  obtain ⟨l,z,load,out⟩ := pass.path
  exact (rx.loadSpanQ load).trans
    ((rx.load load).quietSpanQ (w := w) (out.path.map fun _ _ _ _ _ chk => chk.1))

theorem GroupResult.queueSpan {pc test more stop : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
    {x y : PlatformState} (post : GroupResult w e sig pc test more stop op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y := by
  obtain ⟨k,z,early,_,rest⟩ := post.path
  have mid := early.rx rx
  rcases rest with ⟨_,_,tail⟩|⟨_,_,(⟨tail,_⟩|link)⟩
  · exact (early.queueSpan rx).trans (tail.queueSpan mid)
  · exact (early.queueSpan rx).trans (tail.queueSpan mid)
  · exact (early.queueSpan rx).trans (link.queueSpan mid)

theorem Header.Iteration.queueSpan {p pc more stop : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
    {x y : PlatformState} (out : Header.Iteration w e sig p pc more stop op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y := by
  obtain ⟨_,_,before,rest⟩ := out.path
  rcases rest with ⟨tail,_⟩|⟨_,_,load,group⟩
  · exact (before.queueSpan rx).trans (tail.queueSpan (before.rx rx))
  · exact ((before.queueSpan rx).trans (load.queueSpan (before.rx rx))).trans
      (group.queueSpan (load.rx (before.rx rx)))

theorem Ack.Route.queueSpan {p exit : Addr} {dst : BitVec 3} {h q i j : Nat} {x y : PlatformState}
    (route : Ack.Route w e sig p exit dst h q i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y := by
  rcases route.path with ⟨_,_,run⟩|⟨_,_,_,_,_,run,_,credit⟩
  · exact run.queueSpan rx
  · exact (run.queueSpan rx).trans ((run.rx rx).aenqSpanQ credit.result)

theorem Empty.Result.queueSpan {h i j : Nat} {x y : PlatformState} (out : Empty.Result w e sig h i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.LinkScanCheck e sig) i x j y := by
  obtain ⟨_,_,read,test⟩ := out.path
  obtain ⟨_,_,before,load⟩ := read.path
  exact ((before.queueSpan rx).trans ((before.rx rx).loadSpanQ load)).trans
    (test.toGroupSpan.queueSpan ((before.rx rx).load load))

end Kernel.Proofs.Direct.NicBar
