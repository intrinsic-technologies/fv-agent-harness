import Kernel.Proofs.NicAdminGetcwdCopyAt

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c1 : PlatformState} {l l1 : Nat}

theorem savesPush {rs : Direct.ProcessRun.Regs} {m : Ram} (h : SlotModel.ProcessRun.GetcwdSaves rs m)
    (v : Addr) : SlotModel.ProcessRun.GetcwdSaves rs (memStore m 0x123fea8 v) := by
  have r (a : Addr) (lo : 0x123fee8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
      memLoad (memStore m 0x123fea8 v) a 64 = memLoad m a 64 :=
    read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)
  exact ⟨(r _ (by decide) (by decide)).trans h.bx,(r _ (by decide) (by decide)).trans h.r12,
    (r _ (by decide) (by decide)).trans h.r13,(r _ (by decide) (by decide)).trans h.r14,
    (r _ (by decide) (by decide)).trans h.r15,(r _ (by decide) (by decide)).trans h.bp,
    (r _ (by decide) (by decide)).trans h.ret⟩

theorem callCopyAt {rs : Direct.ProcessRun.Regs} {np : Addr} {y z v : View}
    (h : SlotModel.ProcessRun.CallAt np rs[7] rs[6] y z)
    (saves : SlotModel.ProcessRun.GetcwdSaves rs y.ram) (bound : np.toNat ≤ 0xff) (mt : Matches z v) :
    SlotModel.ProcessRun.GetcwdCopyAt rs np v := by
  have r (t : Nat) (ht : t < 32) : v.regs[t] = z.regs[t] := by rw [mt.regs]
  refine ⟨mt.pc.trans h.pc,(r 4 (by decide)).trans h.sp,(r 1 (by decide)).trans h.len,
    (r 2 (by decide)).trans h.src,(r 13 (by decide)).trans h.count,(r 6 (by decide)).trans h.user,
    (r 7 (by decide)).trans h.proc,?_,?_,bound⟩
  · rw [mt.mem.load (by direct_bounds),h.mem]
    exact word64_at _ _ _
  · exact SlotModel.ProcessRun.GetcwdSaves.frame (by rw [h.mem]; exact savesPush saves _) mt.mem

variable {a : PlatformState} {j n k : Nat} {i : Fin 16} {ip : Addr} {x y : View}

end Kernel.Proofs.Direct.RunGuardCold.Fresh
