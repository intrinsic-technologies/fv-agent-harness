import Kernel.Proofs.FamilyExecPreStrCaller
import Kernel.Proofs.FamilyExecPreArgvNext
import Kernel.Proofs.FamilyExecPreEnvpStr

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem str_keep {i : Fin 16} {x y : View} {L ret : Addr}
    (post : Direct.UserCopy.Str.Post i 0x123fe60 ret x y) (dst : x.regs[6] = L + 0x210b20)
    (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) (a : Addr) {n : Nat}
    (place : (0x100000 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x210b20) ∨
      (0x123fe98 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x1240000)) :
    memLoad y.ram a n = memLoad x.ram a n := by
  obtain ⟨e1, e2⟩ := strbuf_bounds len
  have e3 : ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 := by decide
  refine post.frame.load ⟨by omega,by omega,fun p l u => ?_⟩
  unfold Direct.UserCopy.Str.outside Direct.UserCopy.Str.scratch Window
  rw [dst,room,e1,e2,e3]
  omega

theorem strReturn {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {p : Addr} {x y : View}
    {i : Fin 16} (h : AtStrCopy rs m k p x)
    (post : Direct.UserCopy.Str.Post i 0x123fe60 0x201a6d x y)
    (ew : memLoad m 0x123fee0 64 = rs[1]) (len : (memLoad m 0x210b18 64).toNat ≤ 0x1000) :
    StrCounted rs k y ∧ vecCount y.ram = vecCount m ∧
      memLoad y.ram 0x210b18 64 = memLoad m 0x210b18 64 := by
  have keep := str_keep post h.dst h.room len
  have vc : vecCount y.ram = vecCount m := by
    unfold vecCount
    rw [keep 0x210b14 (.inl ⟨by decide,by decide⟩),keep 0x210b10 (.inl ⟨by decide,by decide⟩),h.ram]
    direct_readback [h.sp]
  refine ⟨⟨⟨post.pc,?_,post.bp.trans h.bp,post.bx.trans h.bx,post.r12.trans h.argv,
    post.r14.trans h.index,?_⟩,?_⟩,vc,?_⟩
  · rw [post.sp]
    decide
  · rw [keep 0x123fee0 (.inr ⟨by decide,by decide⟩),h.ram]
    direct_readback [h.sp]
    exact ew
  · rw [post.r13,h.count,vc]
  · rw [keep 0x210b18 (.inl ⟨by decide,by decide⟩),h.ram]
    direct_readback [h.sp]

theorem envStrReturn {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {p : Addr} {x y : View}
    {i : Fin 16} (h : AtEnvStrCopy rs m k p x)
    (post : Direct.UserCopy.Str.Post i 0x123fe60 0x201b7d x y)
    (ew : memLoad m 0x123fee0 64 = rs[1]) (len : (memLoad m 0x210b18 64).toNat ≤ 0x1000) :
    EnvStrCounted rs k y ∧ vecCount y.ram = vecCount m ∧
      memLoad y.ram 0x210b18 64 = memLoad m 0x210b18 64 := by
  have keep := str_keep post h.dst h.room len
  have vc : vecCount y.ram = vecCount m := by
    unfold vecCount
    rw [keep 0x210b14 (.inl ⟨by decide,by decide⟩),keep 0x210b10 (.inl ⟨by decide,by decide⟩),h.ram]
    direct_readback [h.sp]
  refine ⟨⟨⟨post.pc,?_,post.bp.trans h.bp,post.bx.trans h.bx,post.r12.trans h.slot,
    post.r14.trans h.index,?_⟩,?_⟩,vc,?_⟩
  · rw [post.sp]
    decide
  · rw [keep 0x123fee0 (.inr ⟨by decide,by decide⟩),h.ram]
    direct_readback [h.sp]
    exact ew
  · rw [post.r13,h.count,vc]
  · rw [keep 0x210b18 (.inl ⟨by decide,by decide⟩),h.ram]
    direct_readback [h.sp]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
