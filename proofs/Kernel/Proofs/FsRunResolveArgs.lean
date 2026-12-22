import Kernel.Proofs.FsRunResolveCall
import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.UserCopyRunSlotStr
import Kernel.Proofs.FsRunChannels

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Layout

def Buffer (a : Addr) : Prop :=
  0x629300 ≤ a.toNat ∧ a.toNat+256 ≤ 0x629580

variable {x z : View} {i : Fin 16} {s : Addr}

theorem Called.args (call : Called x s z) (st : Stack s)
    (caller : x.regs[7] = proc lm i) (buf : Buffer x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked x.ram i) :
    UserCopy.Str.Caller i (s+16) 0x203f41 z := by
  obtain ⟨blo,bhi⟩ := buf
  have lo := st.lo
  have hi := st.hi
  have base : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  have len : z.regs[1].toNat = 256 := by rw [call.count]; rfl
  have fr := call.frame st
  have pages := (BootPT.slot_bounds i).1
  refine ⟨⟨⟨by omega,by omega,layout.frame (fr.mono ?_),tree.frame (fr.mono ?_)⟩,
    back.frame (fr.mono ?_),by omega,?_,?_,?_⟩,call.pc,?_,st.area.sub 16 64 (by decide),
    ?_,by decide,call.caller.trans caller,?_⟩
  · intro p hp; unfold Direct.UserMap.layoutArea Window at hp; unfold Window; omega
  · intro p hp; unfold SlotInit.pages Window at hp; unfold Window; omega
  · intro p hp; have := (UserState.slot_high (s := i) (p := p) hp).1; unfold Window; omega
  · rw [call.buf,len]; omega
  · rw [BitVec.add_sub_cancel,call.buf,len]; unfold Separate; omega
  · rw [call.buf,len]
    intro p hp
    unfold Window at hp
    unfold Direct.UserMap.layoutArea SlotInit.pages Window
    omega
  · rw [BitVec.add_assoc]; exact call.sp
  · rw [BitVec.add_assoc]; exact call.fetch
  · rw [call.buf,len]
    exact ⟨by omega,by omega,fun _ l u => .inl ⟨by omega,by omega⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
