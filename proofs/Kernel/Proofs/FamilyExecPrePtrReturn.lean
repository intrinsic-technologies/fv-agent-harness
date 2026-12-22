import Kernel.Proofs.FamilyExecPrePtrPlan
import Kernel.Proofs.FamilyExecPreEnvpPtr

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ptrCall {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {x : View} {i : Fin 16}
    (h : AtPtrCopy rs m k x) (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i)
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (backed : UserRun.SlotBacked x.ram i)
    (present : ∀ j, j < 8 → (peek x.ram (0x123fec0 + bump j)).isSome) :
    PtrCall i (rs[2] + BitVec.ofNat 64 (8*k)) 0x201a05 x :=
  ⟨h.pc,h.sp,by rw [h.ram]; direct_readback [h.sp],by decide,h.proc.trans proc,h.src,h.len,
    h.dst,layout,tree,backed,present⟩

theorem envPtrCall {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {x : View} {i : Fin 16}
    (h : AtEnvPtrCopy rs m k x) (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i)
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (backed : UserRun.SlotBacked x.ram i)
    (present : ∀ j, j < 8 → (peek x.ram (0x123fec0 + bump j)).isSome) :
    PtrCall i (rs[1] + BitVec.ofNat 64 (8*k)) 0x201b14 x :=
  ⟨h.pc,h.sp,by rw [h.ram]; direct_readback [h.sp],by decide,h.proc.trans proc,h.src,h.len,
    h.dst,layout,tree,backed,present⟩

theorem ptr_keep {i : Fin 16} {va ret : Addr} {x y : View}
    (r : Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y) (a : Addr)
    (lo : 0x123fec8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    memLoad y.ram a 64 = memLoad x.ram a 64 := by
  have e3 : ((0x123fe50 : Addr) - 16).toNat = 0x123fe40 := by decide
  have e4 : (0x123fec0 : Addr).toNat = 0x123fec0 := by decide
  have e5 : (8 : Addr).toNat = 8 := by decide
  refine r.frame.load ⟨by omega,by omega,fun p l u => ?_⟩
  unfold Direct.UserCopy.Bulk.scratch Direct.UserCopy.Bulk.dest Window
  simp only [Bool.false_eq_true, ↓reduceIte, e3, e4, e5]
  omega

theorem ptrReturn {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {i : Fin 16} {va : Addr}
    {x y : View} (h : AtPtrCopy rs m k x) (envp : x.regs[13] = rs[1])
    (r : Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 0x201a05 x y) :
    PtrReturned rs k y :=
  ⟨r.pc,by rw [r.sp]; decide,r.bp.trans h.bp,r.bx.trans h.bx,r.r12.trans h.argv,
    r.r13.trans envp,r.r14.trans h.index⟩

theorem envPtrReturn {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {i : Fin 16} {va : Addr}
    {x y : View} (h : AtEnvPtrCopy rs m k x)
    (r : Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 0x201b14 x y)
    (ew : memLoad m 0x123fee0 64 = rs[1]) :
    EnvPtrReturned rs k y := by
  refine ⟨r.pc,by rw [r.sp]; decide,r.bp.trans h.bp,r.bx.trans h.bx,r.r13.trans h.envp,
    r.r12.trans h.slot,r.r14.trans h.index,?_⟩
  rw [ptr_keep r 0x123fee0 (by decide) (by decide),h.ram]
  direct_readback [h.sp]
  exact ew

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
