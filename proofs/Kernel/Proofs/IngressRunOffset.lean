import Kernel.Proofs.IngressRunLengths

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {p pc : Addr} {bad total : Word}

def dataOffset (m : Ram) (p : Addr) : Word := octet m p 46 >>> 4

theorem Header.lowOffset (src : Header D p x) (ip : x.pc = 0x20767b) :
    Leaf D [0x20767b,0x20767f,0x207682,0x207685,0x207688] x
      (fun y => Tests x 0x20768b (low32 x.regs[8] |||
        ((dataOffset x.ram p - 5) >>> 31)) y ∧ low32 y.regs[0] = dataOffset x.ram p) := by
  refine .read ip20767b ip (src.frame.sub 46 1 (by decide)) ?_
    (.issue ip20767f rfl trivial (fun _ => rfl) fun _ =>
     .issue ip207682 rfl trivial (fun _ => rfl) fun _ =>
     .issue ip207685 rfl trivial (fun _ => rfl) fun _ =>
     .issue ip207688 rfl trivial (fun _ => rfl) fun _ => .done ⟨⟨rfl,?_,?_,rfl⟩,?_⟩)
  · change x.regs[6] + bump 46 = _
    rw [src.data]
  · length_regs [dataOffset,octet,PrepMap.lea32]
  · intro j hj ne
    simp at ne
    length_regs [PrepMap.lea32,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]
  · length_regs [dataOffset,octet,PrepMap.lea32]

theorem highOffset (D : Addr → Prop) (ip : x.pc = 0x20768b) :
    Leaf D [0x20768b,0x20768e,0x207691,0x207693,0x207696] x
      (Tests x 0x207699 (low32 x.regs[8] |||
        ((low32 x.regs[11] - (low32 x.regs[0] <<< 2)) >>> 31))) := by
  apply Leaf.atPc ip
  refine .issue ip20768b rfl trivial (fun _ => rfl) fun _ =>
    .issue ip20768e rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207691 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207693 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207696 rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · length_regs [PrepPci.shl32,shl_value]
  · intro j hj ne
    simp at ne
    length_regs [PrepPci.shl32,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

def offsetPCs : List Addr :=
  [0x20767b,0x20767f,0x207682,0x207685,0x207688,0x20768b,0x20768e,0x207691,0x207693,0x207696]

def offsetMask (bad count d : Word) : Word :=
  bad ||| ((d - 5) >>> 31) ||| ((count - (d <<< 2)) >>> 31)

theorem Header.offsets (src : Header D p x) (ip : x.pc = 0x20767b) :
    Leaf D offsetPCs x (Tests x 0x207699
      (offsetMask (low32 x.regs[8]) (low32 x.regs[11]) (dataOffset x.ram p))) := by
  refine (src.lowOffset ip).bind (qs := [0x20768b,0x20768e,0x207691,0x207693,0x207696])
    fun y ⟨lo,off⟩ => (highOffset D lo.ip).weaken fun z hi => ?_
  have out := lo.trans hi
  rw [lo.value,off,lo.keep 11 (by decide) (by decide)] at out
  exact out

end Kernel.Proofs.Direct.IngressFilter
