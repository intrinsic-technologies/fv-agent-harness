import Kernel.Proofs.FamilyFilesEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ServiceNoFile
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (AtDispatchEntry Fresh)
open SlotModel.FsRun.FamilyFiles (AllowedEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem allowed {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {i : Fin 16} {j k nr : Nat} {ip : Addr} {y z u : View}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : Fresh i (view a) y) (hd : SlotModel.SysTransition.Handler y nr 0x200cae z)
    (mt : Matches z u) (entry : AllowedEntry i u) :
    ∀ q : Fin 16, q.val < 3 → q ≠ 1 → q ≠ i := by
  intro q small other eq
  subst q
  have live : Transport.live lm (traceWith e sig b j) i := .inl src.user.runnable
  have ne : i.val ≠ 1 := fun h => other (Fin.ext h)
  have zero := (src.user.system.roles.restricted live small ne).1
  have inp := SlotModel.ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  have saved : memLoad u.ram (fieldAddr i 708) 32 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr i 708) 32 := by
    rw [mt.mem.load (n := 32) inp,hd.mem,
      fresh.afterPush.frame.load (n := 32)
        (SlotModel.ProcessRun.call_outside_field i (off := 708) (by decide) (by decide))]
    exact ent.frame.load inp
  apply entry.cap
  exact saved.trans ((field_load (traceWith e sig b j) i (off := 708) (by decide)).trans
    (congrArg UInt32.toBitVec zero))

end Kernel.Proofs.Direct.ServiceNoFile
