import Kernel.Proofs.RunServiceLink
import Kernel.Proofs.NicBarLinkRss
import Kernel.Proofs.NicBarLinkLast
import Kernel.Proofs.NicBarEmptyPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j : Nat} {pc next : Addr} {op : Form}
  {off : Nat} {src : NicBar.Source}

theorem BootRx.quietSpan (a : BootRx e sig b k x)
    (path : Span e sig (NicExec.Quiet w e sig) k x j y) :
    Span e sig (Preserves e sig) k x j y := by
  obtain ⟨_,run⟩ := a.active
  have proof := path.fold (fun i z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      Span e sig (Preserves e sig) k x i z)
    ⟨run.dma,.zero _ _⟩ fun _ _ _ _ prev step q =>
      ⟨by rw [step.timing.2.2.1,prev.1],prev.2.snoc step (.quiet q prev.1)⟩
  exact proof.2

theorem BootRx.loadSpan (a : BootRx e sig b k x) (out : NicAdmin.LoadResult w e sig pc op k x j y) :
    Span e sig (Preserves e sig) k x j y := by
  obtain ⟨i,u,o,rfl,path,_,_,step⟩ := out.last
  have quiet := path.map fun _ _ _ _ _ pause => pause.quiet
  have pre1 := a.quietSpan quiet
  obtain ⟨_,run⟩ := a.active
  obtain ⟨⟨_,pre⟩,_⟩ := run.follow quiet
  have keep := pre.toScheduled.idle step.edge step.retired (.refl _) (.refl _)
  exact pre1.snoc step.edge keep

theorem BootRx.barSpan (a : BootRx e sig b k x) (out : NicBar.Result w e sig next off src k x j y)
    (trigger : off ∈ triggers)
    (safe : off ≠ Reg.devCtl ∧ off ≠ Reg.rxSqDb ∧ off ≠ Reg.aqDb ∧ off ≠ Reg.mmioRead) :
    Span e sig (Preserves e sig) k x j y := by
  obtain ⟨i,u,o,rfl,path,_,stable,edge,step⟩ := out.last
  have quiet := path.map fun _ _ _ _ _ irq => irq.quiet
  have pre1 := a.quietSpan quiet
  obtain ⟨_,run⟩ := a.active
  obtain ⟨⟨_,pre⟩,_⟩ := run.follow quiet
  have keep := pre.toScheduled.trigger edge step.ram trigger safe
  exact pre1.snoc edge keep

theorem BootRx.aenqSpan (a : BootRx e sig b k x)
    (out : NicBar.Result w e sig next Reg.aenqHead src k x j y) :
    Span e sig (Preserves e sig) k x j y := a.barSpan out (by decide) (by decide)

end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem GroupSpan.rxSpan {i j : Nat} {x y : PlatformState} (post : GroupSpan w e sig i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y :=
  rx.quietSpan post.path

theorem LinkPoll.Part.rxSpan {i j : Nat} {x y : PlatformState} (part : LinkPoll.Part w e sig i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y :=
  rx.quietSpan part.path

theorem LinkPoll.Retried.rxSpan {n i j : Nat} {x y : PlatformState}
    (out : LinkPoll.Retried w e sig n i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y :=
  rx.quietSpan out.path

theorem Header.Owner.rxSpan {p : Addr} {op : UInt8} {h i j : Nat} {up : Bool} {x y : PlatformState}
    (out : Header.Owner w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨_,_,before,read⟩ := out.path
  exact (before.rxSpan rx).trans ((before.rx rx).loadSpan read)

theorem Header.GroupRead.rxSpan {p : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
    {x y : PlatformState} (out : Header.GroupRead w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨_,_,before,read⟩ := out.path
  exact (before.rxSpan rx).trans ((before.rx rx).loadSpan read)

theorem Header.Probe.rxSpan {p : Addr} {op : UInt8} {h i j : Nat} {up : Bool} {x y : PlatformState}
    (out : Header.Probe w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨_,_,before,last⟩ := out.history
  exact (before.rxSpan rx).trans (last.toGroupSpan.rxSpan (before.rx rx))

theorem PayloadPass.rxSpan {pc more : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
    {x y : PlatformState} (pass : PayloadPass w e sig pc more op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨l,z,load,out⟩ := pass.path
  exact (rx.loadSpan load).trans
    ((rx.load load).quietSpan (w := w) (out.path.map fun _ _ _ _ _ chk => chk.1))

theorem GroupResult.rxSpan {pc test more stop : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
    {x y : PlatformState} (post : GroupResult w e sig pc test more stop op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨k,z,early,_,rest⟩ := post.path
  have mid := early.rx rx
  rcases rest with ⟨_,_,tail⟩|⟨_,_,(⟨tail,_⟩|link)⟩
  · exact (early.rxSpan rx).trans (tail.rxSpan mid)
  · exact (early.rxSpan rx).trans (tail.rxSpan mid)
  · exact (early.rxSpan rx).trans (link.rxSpan mid)

theorem Header.Iteration.rxSpan {p pc more stop : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
    {x y : PlatformState} (out : Header.Iteration w e sig p pc more stop op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨_,_,before,rest⟩ := out.path
  rcases rest with ⟨tail,_⟩|⟨_,_,load,group⟩
  · exact (before.rxSpan rx).trans (tail.rxSpan (before.rx rx))
  · exact ((before.rxSpan rx).trans (load.rxSpan (before.rx rx))).trans
      (group.rxSpan (load.rx (before.rx rx)))

theorem Ack.Route.rxSpan {p exit : Addr} {dst : BitVec 3} {h q i j : Nat} {x y : PlatformState}
    (route : Ack.Route w e sig p exit dst h q i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y := by
  rcases route.path with ⟨_,_,run⟩|⟨_,_,_,_,_,run,_,credit⟩
  · exact run.rxSpan rx
  · exact (run.rxSpan rx).trans ((run.rx rx).aenqSpan credit.result)

theorem Empty.Result.rxSpan {h i j : Nat} {x y : PlatformState} (out : Empty.Result w e sig h i x j y)
    (rx : RunService.BootRx e sig b i x) : Span e sig (RunService.Preserves e sig) i x j y := by
  obtain ⟨_,_,read,test⟩ := out.path
  obtain ⟨_,_,before,load⟩ := read.path
  exact ((before.rxSpan rx).trans ((before.rx rx).loadSpan load)).trans
    (test.toGroupSpan.rxSpan ((before.rx rx).load load))

end Kernel.Proofs.Direct.NicBar
