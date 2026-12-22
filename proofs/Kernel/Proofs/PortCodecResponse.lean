import Kernel.Proofs.PortCodecResetHistory
import Kernel.Proofs.RunNmiInterval
import Kernel.Proofs.EntryRestoreStringResponse
import Kernel.Proofs.EntryRestoreStringCold

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore.Handoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {j l i k : Nat} {o : StepObs}

def ResponsePost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k : Nat) (c : PlatformState) : Prop :=
  ∃ j l a, Ramfs.Returned w e sig model j l a ∧ RunGuardCold.Response w e sig model l a k c ∧
    Ramfs.Ready w c.cpu.external ∧ Registry.PC.Before (traceWith e sig model) k ∧ StringReady c

private theorem coldRing (h : Nmi.Tracked w e sig k b c o) : b.cpu.CPL = 0 := by
  rw [← (raised_fields (sig k) b).2.2.2.2.2.2.1]
  cases h.replay with
  | issue proof => exact proof.boundary.core.priv
  | enter cpu _ _ => exact cpu.core.priv
  | leave paused =>
    letI : Bindings := bindAt e (raiseSignal (sig k) b)
    exact (paused.cpu (raiseSignal (sig k) b).tsc).armed.model.priv

theorem coldEarly (h : RunGuardCold.Tracked w e sig k b c o) :
    KernelEarly w e sig k b c o :=
  ⟨coldRing h.1,⟨.cold h.1,h.1.control,by rw [h.1.cold.quiet]⟩,BootPair.ModelReplay.cold h.1.replay⟩

theorem initEarly (h : BootPair.Paired w e sig (NicExec.InitCheck w e sig) k b c o) :
    KernelEarly w e sig k b c o :=
  ⟨h.1.beforeConsole.1,⟨h.1.run,h.1.control,h.1.beforeConsole.2.1⟩,h.2⟩

def ResponseHistory (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k : Nat) (c : PlatformState) : Prop :=
  ∃ j l a, Ramfs.Returned w e sig model j l a ∧ RunGuardCold.Response w e sig model l a k c ∧
    Ramfs.Ready w c.cpu.external ∧ Registry.PC.Before (traceWith e sig model) k ∧
    StringReady c ∧ StringStep a c

theorem ResponseHistory.post (h : ResponseHistory w e sig model k c) :
    ResponsePost w e sig model k c := by
  obtain ⟨j,l,x,ret,out,ready,prior,strings,_⟩ := h
  exact ⟨j,l,x,ret,out,ready,prior,strings⟩

theorem responseTail (hb : Booted pin w e model) (ret : Ramfs.Returned w e sig model j l a)
    (prior : Registry.PC.Before (traceWith e sig model) l) (strings : StringReady a) :
    Resume.PlanCost e sig (KernelEarly w e sig) 15 l a (ResponseHistory w e sig model) := by
  have kept := Registry.PC.retain (StringStep.response ret hb) prior
    ret.afterAt.reached.actual ret.afterAt.reached.covered
  apply (kept.map (Q := KernelEarly w e sig) (fun _ _ _ _ _ h => initEarly h)).weaken
  rintro _ _ ⟨⟨step,out,ready⟩,before⟩
  exact ⟨j,l,a,ret,out,ready,before,step.ready strings,step⟩

end Kernel.Proofs.Direct.PortCodec
