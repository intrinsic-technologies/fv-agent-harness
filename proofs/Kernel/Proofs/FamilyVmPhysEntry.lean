import Kernel.Proofs.FamilyVmPhysTick
import Kernel.Proofs.FamilyVmPhysRoute
import Kernel.Proofs.PrepMapSeekEntry
import Kernel.Proofs.VisitReadFreshEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept kept_roles kept_files)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem histStepVm {model : PlatformState} {t : Nat} {u v : PlatformState} {o : StepObs}
    (h : Registry.PC.Avoid.Step HistKept w e sig t u v o) : VmLog w e sig model t u v o :=
  VmLog.ofLogged ⟨h.1.kernel,h.1.safe,h.1.frame.mono fun p r => kept_roles p r,
    h.1.frame.mono fun p f => kept_files p f,h.1.mxcsr,h.1.control⟩ h.2

theorem handlerSelected (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c)
    (rd : SlotModel.Ready w e c) (kc : KernelState c) (kp : Kept a c) (dk : DataKept a c)
    (fresh : Fresh i (view a) y) (hd : SysTransition.Handler y n 0x200cae x)
    (mt : Matches x (view c)) : Selected w e i c := by
  have sel := ent.selected
  have tbl : Frame BootPT.area (view a).ram x.ram := by
    rw [hd.mem]
    exact fresh.afterPush.frame.mono fun _ h => (Kernel.Proofs.Direct.SlotModel.SysSeek.onTables i h).2
  have path := hist.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ h => (histStepVm (model := a) h).step.1
  exact ⟨rd,kc,sel.system.transfer kp.regs,rd.image sel.image (tbl.trans (matchTables mt)),
    kp.root.trans sel.root,ReloadEvent.memory path sel.ready rd kp sel.memory,
    by rw [dk.debugctl]; exact sel.off⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
