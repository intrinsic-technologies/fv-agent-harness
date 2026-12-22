import Kernel.Proofs.UserCopyCaller
import Kernel.Proofs.UserCopyTargetBounds
import Kernel.Proofs.UserCopyRunLow

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec.Platform
open Direct.UserCopy.Bulk (Buffers user)
open SlotModel.UserCopy.Bulk (Request Low)
set_option autoImplicit false
set_option maxRecDepth 8192

variable {i : Fin 16} {va s ret len q k : Addr} {m : Ram}
  {D P : Addr → Prop} {x : View} {wr : Bool}

theorem Entry.out (req : Request m true i va len s ret x)
    (buf : len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
      Buffers SlotModel.HighCert.Writable (fun _ => False) true i
        (user (!true) x) q len s x.ram) : Entry i x :=
  .bulk req fun ne ok => ⟨q,buf ne ok,fun e => by contradiction⟩

theorem Entry.lowIn (req : Request m false i va len s ret x)
    (area : Low i q len s x.ram) (dst : x.regs[6] = q)
    (target : Target x.regs[4] q len) : Entry i x := by
  refine .bulk req fun _ _ => ⟨q,?_,fun _ => ⟨dst.symm,target⟩⟩
  change Buffers _ _ false i x.regs[6] q len s x.ram
  rw [dst]
  exact area.buffers _ false

theorem Entry.execPointer (req : Request m false i va 8 0x123fe50 ret x)
    (area : Low i 0x123fec0 8 0x123fe50 x.ram) (dst : x.regs[6] = 0x123fec0) : Entry i x := by
  refine .lowIn req area dst ?_
  rw [req.sp]
  exact Target.execPointer

theorem Entry.vectors {t : Addr} (req : Request m false i va len (t-16) ret x)
    (area : Low i (t+64) len (t-16) x.ram) (dst : x.regs[6] = t+64)
    (sp : x.regs[4] = t+56)
    (lo : 0x1220060 ≤ t.toNat) (hi : t.toNat + 384 ≤ 0x123fff8) (size : len.toNat ≤ 256) :
    Entry i x := by
  refine .lowIn req area dst ?_
  rw [sp]
  exact Target.vectors lo hi size

theorem Entry.poll {t : Addr} (req : Request m false i va len (t-424) ret x)
    (area : Low i (t-344) len (t-424) x.ram) (dst : x.regs[6] = t-344)
    (lo : 0x12201b8 ≤ t.toNat) (hi : t.toNat ≤ 0x123fff0) (size : len.toNat ≤ 256) :
    Entry i x := by
  refine .lowIn req area dst ?_
  rw [req.sp]
  exact Target.poll lo hi size

theorem Entry.write (req : Request m false i va len s ret x)
    (area : Low i 0x629980 len s x.ram) (dst : x.regs[6] = 0x629980)
    (size : len.toNat ≤ 4096) : Entry i x :=
  .lowIn req area dst (Target.write size)

theorem Entry.execString {t : Addr} (req : SlotModel.UserCopy.Str.Caller i s ret x)
    (dst : x.regs[6] = t+0x210b20) (room : x.regs[1] = 0x1000-t) (used : t.toNat ≤ 0x1000) :
    Entry i x := by
  refine .string req ?_
  rw [dst,room]
  exact Target.execString used

theorem Entry.path (req : SlotModel.UserCopy.Str.Caller i s ret x)
    (dst : x.regs[6] = q) (room : x.regs[1] = 256) (buf : q = 0x629300 ∨ q = 0x629440) :
    Entry i x := by
  refine .string req ?_
  rw [dst,room]
  exact Target.path buf

end Kernel.Proofs.Direct.CopyGuard
