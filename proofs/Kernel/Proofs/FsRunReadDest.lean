import Kernel.Proofs.FsRunReadGuards

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Layout

variable {x : View} {i : Nat} {s d : Addr} {u : Fin 16}

theorem length_request (x : View) (i : Nat) : length x i ≤ x.regs[1].toNat :=
  Nat.min_le_right _ _

theorem Destination.scratch (st : Stack s) (ptr : x.regs[2] = d)
    (start : 0x629300 ≤ d.toNat) (stop : d.toNat + x.regs[1].toNat ≤ 0x62a980)
    (back : Present x.ram) : Destination x i s d := by
  have len := length_request x i
  have stack := st.lo
  have bound := st.hi
  have area : Inside Workspace d (length x i) :=
    ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  exact ⟨by unfold Separate; omega,start,.inl ⟨ptr,area⟩,
    fun j hj => back _ (Workspace.input (area.byte j hj))⟩

theorem Destination.kbuf (st : Stack s) (ptr : x.regs[2] = 0x629980)
    (size : x.regs[1].toNat ≤ 4096) (back : Present x.ram) : Destination x i s 0x629980 :=
  .scratch st ptr (by decide) (by change 0x629980 + _ ≤ _; omega) back

theorem Destination.elf_slot (st : Stack s) (ptr : x.regs[2] = Direct.HighCopy.kva d)
    (start : (c6iMetalLayout.slotBase u).toNat ≤ d.toNat)
    (stop : d.toNat + x.regs[1].toNat ≤ (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u)
    (back : UserRun.SlotBacked x.ram u) : Destination x i s d := by
  have len := length_request x i
  have lo : 47 * 2^30 ≤ (c6iMetalLayout.slotBase u).toNat := (c6iMetalLayout_slotBounds u).1
  have hi : d.toNat + length x i ≤ (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u :=
    by omega
  have high := Direct.HighCopy.slot u start hi
  have area : HighCert.Store x.ram (Direct.HighCopy.kva d) d (length x i) :=
    Direct.HighCopy.slot_region start hi back
  have stack := st.hi
  have limit := area.hi
  refine ⟨by unfold Separate; omega,by omega,.inr ⟨?_,by omega⟩,area.present⟩
  rw [ptr]
  exact high

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
