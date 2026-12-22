import Kernel.Proofs.FamilyExecPreStrCaller
import Kernel.Proofs.UserCopyRunComplete

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem strBootFrame {i : Fin 16} {x y : View} {L ret : Addr}
    (post : Direct.UserCopy.Str.Post i 0x123fe60 ret x y) (dst : x.regs[6] = L + 0x210b20)
    (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) :
    Frame BootPT.area x.ram y.ram := by
  obtain ⟨e1, e2⟩ := strbuf_bounds len
  have e3 : ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 := by decide
  refine post.frame.mono fun p hp => ?_
  unfold BootPT.area at hp
  unfold Direct.UserCopy.Str.outside Direct.UserCopy.Str.scratch Window
  rw [dst,room,e1,e2,e3]
  omega

theorem ptrBootFrame {i : Fin 16} {va ret : Addr} {x y : View}
    (r : Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y) :
    Frame BootPT.area x.ram y.ram := by
  have e3 : ((0x123fe50 : Addr) - 16).toNat = 0x123fe40 := by decide
  have e4 : (0x123fec0 : Addr).toNat = 0x123fec0 := by decide
  have e5 : (8 : Addr).toNat = 8 := by decide
  refine r.frame.mono fun p hp => ?_
  unfold BootPT.area at hp
  unfold Direct.UserCopy.Bulk.scratch Direct.UserCopy.Bulk.dest Window
  simp only [Bool.false_eq_true, ↓reduceIte, e3, e4, e5]
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
