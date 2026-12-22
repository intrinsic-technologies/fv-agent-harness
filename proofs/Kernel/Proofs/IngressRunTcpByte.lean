import Kernel.Proofs.IngressRunTcpMask

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y : View} {pc : Addr} {n i k id off : Nat} {f : ByteArray}

structure ByteInput (D : Addr → Prop) (id off : Nat) (f : ByteArray)
    (n i : Nat) (x : View) : Prop where
  src : Source D x.ram (ptr id off) f.size
  pay : RunService.Payload x.ram id off f
  data : x.regs[6] = ptr id off
  cursor : x.regs[11] = bump i
  finish : low32 x.regs[9] = BitVec.ofNat 32 (33+n)

theorem Masked.useByte {d : Disp} {code : List UInt8} {len : Nat} {s : UInt8}
    (a : Masked x pc k y) (h : ByteInput D id off f n i x)
    (hi : i+k < f.size) (disp : d.value = bump k)
    (read : LoadAt pc code len 8 1 (.sib 6 (some 11) 0 d))
    (mask : SlotModel.Site (pc+bump len) (and32 0xc8))
    (shift : SlotModel.Site (pc+bump len+2) (PrepPci.shl32 0xe0 s))
    (add : SlotModel.Site (pc+bump len+2+3) (PrepMap.add32X 0x41 0xc2)) :
    Leaf D [pc,pc+bump len,pc+bump len+2,pc+bump len+2+3] y
      (Added x (pc+bump len+2+3+3)
        (low32 x.regs[10] + (maskedByte f n i k <<< shiftCount 32 s.toBitVec))) := by
  have src := h.src.sub (i+k) 1 hi
  rw [← a.ram] at src
  have ea : y.ea (.sib 6 (some 11) 0 d) len = ptr id off + bump (i+k) := by
    change y.regs[6] + (y.regs[11] <<< 0) + d.value = _
    rw [a.keep 6 (by decide) (by decide),a.keep 11 (by decide) (by decide),
      h.data,h.cursor,BitVec.shiftLeft_zero,disp,BitVec.add_assoc,bump_add]
  refine (addByte a.ip src ea read mask shift add).weaken fun _ b =>
    ⟨b.ip,?_,(a.keep.mono (by simp)).trans b.keep,b.ram.trans a.ram⟩
  rw [b.acc,a.keep 10 (by decide) (by decide),a.val,a.ram,payload_load h.pay hi,
    h.cursor,h.finish,low32,low32,bump,BitVec.setWidth_ofNat_of_le (by decide),
    BitVec.and_comm]
  rfl

def highPCs : List Addr :=
  [0x20773c,0x20773f,0x207742,0x207745,0x207748,0x20774d,0x20774f,0x207752]

def lowPCs : List Addr :=
  [0x207755,0x207759,0x20775c,0x20775f,0x207762,0x207768,0x20776a,0x20776d]

def oddPCs : List Addr :=
  [0x20777b,0x20777e,0x207781,0x207784,0x207787,0x20778c,0x20778e,0x207791]

theorem ByteInput.high (h : ByteInput D id off f n i x) (ip : x.pc = 0x20773c) (hi : i < f.size) :
    Leaf D highPCs x (Added x 0x207755 (low32 x.regs[10] + (maskedByte f n i 0 <<< 8))) := by
    have start : Leaf D [0x20773c,0x20773f,0x207742,0x207745] x
        (Masked x 0x207748 0) := maskHigh D ip ip20773c ip20773f ip207742 ip207745
    refine start.bind (qs := [0x207748,0x20774d,0x20774f,0x207752]) fun _ a => ?_
    have step := a.useByte h hi rfl ip207748 ip20774d ip20774f ip207752
    rw [show shiftCount 32 (8 : UInt8).toBitVec = 8 by decide +kernel] at step
    exact step

theorem ByteInput.low (h : ByteInput D id off f n i x) (ip : x.pc = 0x207755)
    (hi : i+1 < f.size) :
    Leaf D lowPCs x (Added x 0x207770 (low32 x.regs[10] + maskedByte f n i 1)) := by
  refine (maskLow D ip).bind (qs := [0x207762,0x207768,0x20776a,0x20776d]) fun _ a => ?_
  have step := a.useByte h hi rfl ip207762 ip207768 ip20776a ip20776d
  exact step.weaken fun _ b =>
    ⟨b.ip,b.acc.trans (congrArg (low32 x.regs[10] + ·) (BitVec.shiftLeft_zero _)),b.keep,b.ram⟩

theorem ByteInput.odd (h : ByteInput D id off f n i x) (ip : x.pc = 0x20777b) (hi : i < f.size) :
    Leaf D oddPCs x (Added x 0x207794 (low32 x.regs[10] + (maskedByte f n i 0 <<< 8))) := by
    have start : Leaf D [0x20777b,0x20777e,0x207781,0x207784] x
        (Masked x 0x207787 0) := maskHigh D ip ip20777b ip20777e ip207781 ip207784
    refine start.bind (qs := [0x207787,0x20778c,0x20778e,0x207791]) fun _ a => ?_
    have step := a.useByte h hi rfl ip207787 ip20778c ip20778e ip207791
    rw [show shiftCount 32 (8 : UInt8).toBitVec = 8 by decide +kernel] at step
    exact step

theorem ByteInput.pair (h : ByteInput D id off f n i x) (ip : x.pc = 0x20773c)
    (hi : i+1 < f.size) :
    Leaf D (highPCs ++ lowPCs) x (Added x 0x207770
      (low32 x.regs[10] + (maskedByte f n i 0 <<< 8) + maskedByte f n i 1)) := by
  refine (h.high ip (by omega)).bind (qs := lowPCs) fun y a => ?_
  have next : ByteInput D id off f n i y := by
    refine ⟨?_,?_,(a.keep 6 (by decide) (by decide)).trans h.data,
      (a.keep 11 (by decide) (by decide)).trans h.cursor,?_⟩
    · rw [a.ram]; exact h.src
    · rw [a.ram]; exact h.pay
    · rw [a.keep 9 (by decide) (by decide),h.finish]
  refine (next.low a.ip hi).weaken fun _ b =>
    ⟨b.ip,?_,a.keep.trans b.keep,b.ram.trans a.ram⟩
  rw [b.acc,a.acc]

end Kernel.Proofs.Direct.IngressFilter
