import Kernel.Proofs.AssemblySliceOffline
import Kernel.Proofs.AssemblySliceRequest
import Kernel.Proofs.RunGuardRequest
import Kernel.Proofs.RegistryPCStartUser
import Kernel.Proofs.RunNmiPrefix
import Kernel.Proofs.LoaderBoundaryColdByte

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Elf Kernel.Spec.PageTable ProcRecovery
open RunGuardCold (FirstStop)
open KeyHandoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a y c : PlatformState} {up : Bool} {j k l n : Nat} {r : Regs}

def Installed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (up : Bool) (j : Nat) (y : PlatformState) : Resume.Post :=
  fun l c => ∃ s z i d, LoaderBoundary.AtHandoff w e sig b j y s z ∧
    WipeSource w e sig b up s z ∧ LoaderBoundary.ScrubInput w e sig b s z up i d ∧
    i + 249 ≤ l ∧ BootPair.FirstVisit (Registry.Wipe.Launched w e sig b up z i d) l c

theorem Installed.chosen (p : Installed w e sig b up j y l c) (hb : Booted pin w e b) :
    Chosen FirstStop w e sig b l c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := p
  exact FirstStop.ofLaunch hb launch

theorem installReported (hb : Booted pin w e b)
    (exit : BootPair.Reported w e sig b r up k n a j y)
    (bp : r[5] = 0x123fff0) (strings : EntryRestore.Handoff.StringReady y)
    (before : Registry.PC.Before (traceWith e sig b) j) (tables : UserRun.TableFrame b y)
    (mac : NicAdmin.Mac.Continuing w e sig b j) (hist : MacLog.At w e sig b j)
    (dev : DmaRun.BootDevice e sig b up j y) (cpu : WipeCpu b.cpu y.cpu)
    (path : Span e sig (StagePrefix e sig) 0 b j y) :
    Resume.Plan e sig (Tick w e sig b) j y (Installed w e sig b up j y) := by
  have steps := (path.traced (b₀ := b) rfl covered_zero).2.2
  have logs : Journals e sig b j := fun t lt => (steps t (Nat.zero_le _) lt).1.2.1
  obtain ⟨seg,sys,dbg⟩ := cpu.boot hb
  have pos := exit.done.pos
  apply (exit.scrub hb bp strings before tables (stageFrame hb path) mac hist).bind
  rintro i d ⟨s,z,hand,input⟩
  have src := WipeSource.fromHandoff hb path exit mac hist seg hand
  have plan := Registry.Wipe.fromHandoff hb pos.atIndex hand input seg pos.prior logs sys dbg dev
  apply plan.history.plan.weaken
  rintro l c ⟨_,lo,first⟩
  exact ⟨s,z,i,d,hand,src,input,lo,first⟩

end Kernel.Proofs.Direct.Assembly.Slice
