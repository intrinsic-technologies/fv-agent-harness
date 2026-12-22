import Kernel.Proofs.FamilyVmMmapEarly
import Kernel.Proofs.FamilyVmTyped

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes Origin)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources AnswerStop)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {s : Fin 16} {x u y z : View} {v : Addr} {t : TraceStates} {j : Nat} {ip : Addr}

theorem scheduledAny {nr : Nat} (h : Scheduled s y v z) (r : Started s nr x y) :
    UnmappedAtSchedule s x v z :=
  ⟨h.toAtSchedule,h.value,(r.frame.mono fun _ hp => hp.1).trans
    (h.frame.mono fun _ hp => ⟨⟨hp.2.1,hp.2.2.1⟩,hp.2.2.2⟩),
    r.guards.trans h.guards,fun img => h.image (img.frame r.protected),
    fun bounds => h.brk (r.brk bounds)⟩

structure FixedLow (x : View) : Prop where
  len : x.regs[6] ≠ 0
  anon : x.regs[10].setWidth 32 &&& 0x20#32 ≠ 0
  fixed : fixedOf x.regs[10] ≠ 0
  low : x.regs[7] >>> 33 = 0

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
