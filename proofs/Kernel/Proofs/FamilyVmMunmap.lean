import Kernel.Proofs.FamilyVmRun
import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.UserAllocRunOrigin
import Kernel.Proofs.UserAllocRunResume

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (pageUp hugeUp munmapSpan4K munmapSpan2M)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.UserMap.CheckedUnmap (Step)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin GuardBytes AtDispatchEntry)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser)
open Unmap (choose chooseCost finishCost result EffectOn rejected endSmall endHuge)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {x : View} {t : TraceStates} {j : Nat} {ip : Addr}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState}

theorem layoutInput {p : Addr} (hp : UserMap.layoutArea p) : Inputs p := by
  unfold UserMap.layoutArea Window at hp
  exact .inr (.inr (.inl ⟨by omega,by omega⟩))

variable [Kernel.Proofs.NetworkConfig]

theorem arenaOf {m : Ram} {i : Fin 16} (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (fr : Frame Inputs (traceWith e sig b j).cpu.external m) : Arena i m := by
  exact ⟨src.resources.words.1.frame (fr.mono fun _ hp => layoutInput hp),
    fun _ => (fr.load (UserMap.cr3_input i)).trans src.peers.active.root⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
