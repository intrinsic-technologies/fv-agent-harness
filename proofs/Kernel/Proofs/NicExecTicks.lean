import Kernel.Proofs.Assembly
import Kernel.Proofs.BootContinuationAdmin
import Kernel.Proofs.BootContinuationFlag
import Kernel.Proofs.BootContinuationNicCheck
import Kernel.Proofs.NicExecOffline
import Kernel.Proofs.PortCodecControl
import Kernel.Proofs.NicExecFlagPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Tick

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k : Nat} {o : StepObs} {pc : Addr} {v : BitVec 32}

theorem nicQuiet (h : NicExec.Quiet w e sig k x y o) : Tick w e sig b k x y o :=
  ⟨h.ring,h.control,.live h.tracked,h.modelReplay,.inl h.tracked.uart⟩

theorem nicGuarded (h : NicExec.Guarded w e sig k x y o) : Tick w e sig b k x y o :=
  nicQuiet h.1

theorem nicClear (h : NicExec.ClearStep w e sig k x y o) : Tick w e sig b k x y o :=
  nicQuiet h.1

theorem nicFlag (h : NicExec.FlagStep w e sig pc v k x y o) : Tick w e sig b k x y o := by
  rcases h with irq | wr
  · exact nicQuiet irq.quiet
  · obtain ⟨_,bytes,_⟩ := wr.site.code
    exact ⟨wr.ring,⟨fun _ => wr.ip.symm ▸ bytes.1,wr.before.cpu.masked⟩,
      .live wr.tracked,wr.modelReplay,.inl wr.tracked.uart⟩

theorem nicLoad (h : NicAdmin.LoadCheck w e sig k x y o) : Tick w e sig b k x y o := by
  rcases h with irq | ⟨_,_,wr⟩
  · exact nicQuiet irq.quiet
  · exact ⟨wr.before.cpu.core.priv,⟨fun _ => wr.ip.symm ▸ wr.site.bytes.1,wr.before.cpu.masked⟩,
      .live wr.tracked,wr.modelReplay,.inl wr.tracked.uart⟩

theorem nicDma (h : FlowCert.Tracked w e sig k x y o) : Tick w e sig b k x y o :=
  ⟨h.ring,h.control,.live h.live,h.modelReplay,.inl h.live.uart⟩

theorem nicBar (h : NicBar.Checked w e sig k x y o) : Tick w e sig b k x y o :=
  ⟨h.ring,h.control,h.run,h.modelReplay,.inl h.uart⟩

theorem nicAdmin (h : NicExec.AdminCheck w e sig k x y o) : Tick w e sig b k x y o :=
  h.elim (fun dma => nicDma dma.1) fun other => other.elim nicBar nicGuarded

theorem nicRead (h : NicAdmin.ReadCheck w e sig k x y o) : Tick w e sig b k x y o :=
  h.elim nicGuarded fun other =>
    other.elim (fun dma => nicDma dma.1) fun rest => rest.elim nicLoad nicBar

theorem nicShutdown (h : NicExec.ShutdownStep w e sig k x y o) : Tick w e sig b k x y o :=
  h.elim (fun stop => stop.elim nicClear nicBar) nicRead

end Kernel.Proofs.Direct.Assembly.Tick
