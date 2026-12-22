import Kernel.Proofs.FamilyExecPreEnvpPtr
import Kernel.Proofs.UserCopyRunSlotStr

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem strbuf_bounds {L : Addr} (len : L.toNat ≤ 0x1000) :
    (L + 0x210b20).toNat = L.toNat + 0x210b20 ∧
    (0x1000 - L).toNat = 0x1000 - L.toNat := by
  refine ⟨addr_sum L 0x210b20 (by omega), ?_⟩
  simp [BitVec.toNat_sub]
  omega

theorem strCallerOf {x : View} {i : Fin 16} {ret L : Addr} (pc : x.pc = 0x205db0)
    (sp : x.regs[4] = 0x123fe98) (dst : x.regs[6] = L + 0x210b20)
    (room : x.regs[1] = 0x1000 - L) (fetch : memLoad x.ram 0x123fe98 64 = ret)
    (low : ret.toNat < 2^30) (proc : x.regs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i)
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (backed : UserRun.SlotBacked x.ram i) (len : L.toNat ≤ 0x1000) :
    UserCopy.Str.Caller i 0x123fe60 ret x := by
  obtain ⟨e1, e2⟩ := strbuf_bounds len
  have e3 : ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 := by decide
  have e4 : (0x123fe60 : Addr).toNat = 0x123fe60 := by decide
  have pml := (BootPT.slot_bounds i).1
  refine ⟨⟨⟨by decide,by decide,layout,tree⟩,backed,by decide,?_,?_,?_⟩,pc,?_,?_,fetch,low,proc,?_⟩
  · rw [dst,room,e1,e2]
    omega
  · unfold Separate
    rw [dst,room,e1,e2,e3]
    omega
  · intro a ha
    rw [dst,room,e1,e2] at ha
    unfold Direct.UserMap.layoutArea SlotInit.pages Window
    unfold Window at ha
    omega
  · rw [sp]
    decide
  · exact ⟨by decide,by decide,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩
  · rw [dst,room]
    exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem strCaller {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {p : Addr} {x : View}
    {i : Fin 16} (h : AtStrCopy rs m k p x)
    (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i)
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (backed : UserRun.SlotBacked x.ram i) (len : (memLoad m 0x210b18 64).toNat ≤ 0x1000) :
    UserCopy.Str.Caller i 0x123fe60 0x201a6d x :=
  strCallerOf h.pc h.sp h.dst h.room (by rw [h.ram]; direct_readback [h.sp]) (by decide)
    (h.proc.trans proc) layout tree backed len

theorem envStrCaller {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {p : Addr} {x : View}
    {i : Fin 16} (h : AtEnvStrCopy rs m k p x)
    (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i)
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (backed : UserRun.SlotBacked x.ram i) (len : (memLoad m 0x210b18 64).toNat ≤ 0x1000) :
    UserCopy.Str.Caller i 0x123fe60 0x201b7d x :=
  strCallerOf h.pc h.sp h.dst h.room (by rw [h.ram]; direct_readback [h.sp]) (by decide)
    (h.proc.trans proc) layout tree backed len

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
