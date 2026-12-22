import Kernel.Proofs.AssemblyExecReply
import Kernel.Proofs.FamilyExecPreEnter

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i : Fin 16} {j k : Nat} {ip : Addr} {u : View}

theorem savedWordKept (q : Addr) (lo : 0x123fee8 ≤ q.toNat) (hi : q.toNat + 8 ≤ 0x123ff20) :
    Inside PreKept q 8 :=
  ⟨by omega,by omega,fun p l u => ⟨((stack_ws q (by omega) (by omega)).2.2 p l u).input,by
    unfold ExecPreScratch Window
    omega⟩⟩

variable [Kernel.Proofs.NetworkConfig]

theorem commitReplyWords (_ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) {r : Ram}
    (kept : Frame PreKept (execStack u.regs u.ram) r) :
    memLoad r 0x123fee8 64 = Direct.Schedule.stackTF ∧
      memLoad r 0x123ff08 64 = SlotModel.Schedule.stride i ∧
      memLoad r 0x123ff48 64 = 0x2070b2 := by
  obtain ⟨y,f,keep,mem⟩ := route.fresh
  have fr : Frame ReplyKeep (SysTransition.pushed y) r := by
    rw [← mem]
    exact ((execStack_frame u.regs u.ram).mono fun _ hp => hp.2).trans (kept.mono fun _ hp => hp.1)
  refine ⟨?_,?_,(fr.load (n := 64) returnKept).trans f.afterPush.ret.read⟩
  · rw [kept.load (n := 64) (savedWordKept 0x123fee8 (by decide) (by decide))]
    unfold execStack
    rw [read_back _ _ _ (by decide) (by decide)]
    exact (keep 3 (by decide) (by decide)).trans f.bx
  · rw [kept.load (n := 64) (savedWordKept 0x123ff08 (by decide) (by decide))]
    unfold execStack
    direct_readback [f.stride]
    exact (keep 15 (by decide) (by decide)).trans f.stride

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
