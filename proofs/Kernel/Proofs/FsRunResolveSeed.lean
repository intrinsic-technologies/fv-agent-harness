import Kernel.Proofs.FsRunResolveStart

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def NameBuf (a : Addr) : Prop :=
  0x629400 ≤ a.toNat ∧ a.toNat + 61 ≤ 0x629580

def seeded (x : View) (s : Addr) (m : Ram) : Ram :=
  let m := memStore m x.regs[9] 0#8
  let m := memStore m (s+112) x.regs[8]
  let m := memStore m (s+120) x.regs[1]
  memStore m (s+88) x.regs[9]

structure Cursor (x : View) (s : Addr) (cur : BitVec 32) (k : Nat) (z : View) : Prop where
  sp : z.regs[4] = s+80
  bp : z.regs[5] = s+176
  buf : z.regs[12] = x.regs[2]
  name : z.regs[3] = x.regs[9]
  curReg : z.regs[8] = cur.setWidth 64
  pos : z.regs[13] = bump k
  ino : z.regs[14] = x.regs[8]
  dir : z.regs[15] = x.regs[1]

structure Ready (x y : View) (s : Addr) (cur : BitVec 32) (z : View) : Prop
    extends Cursor x s cur 0 z where
  pc : z.pc = 0x203f99
  ram : z.ram = seeded x s y.ram

variable {x y z : View} {s ret a : Addr} {i : Fin 16} {cur : BitVec 32} {j : Nat}

theorem NameBuf.area (h : NameBuf a) : Inside Workspace a 61 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun _ l u => .inl ⟨by omega,by omega⟩⟩

theorem seed (c : Copied x s ret y) (h : Selected y cur z) (st : Stack s)
    (name : NameBuf x.regs[9]) : Cert 6 z (Ready x y s cur) := by
  have bx := (h.keep 3 (by decide) (by decide)).trans c.name
  have sp := (h.keep 4 (by decide) (by decide)).trans c.sp
  have bp := (h.keep 5 (by decide) (by decide)).trans c.bp
  have buf := (h.keep 12 (by decide) (by decide)).trans c.buf
  have ino := (h.keep 14 (by decide) (by decide)).trans c.ino
  have dir := (h.keep 15 (by decide) (by decide)).trans c.dir
  apply Cert.atPc h.pc
  slot_step ip203f6a with [Form.legacyStoreImm8,bx]
  · exact ⟨by have := name.area.1; omega,name.area.2.1,
      fun p l u => name.area.2.2 p l (by omega)⟩
  slot_step ip203f6d with [Direct.PrepCert.Form.xor32X]
  slot_step ip203f70 with [bp,ino,BitVec.add_assoc]
  · exact st.area.sub 112 8 (by decide)
  slot_step ip203f74 with [bp,dir,BitVec.add_assoc]
  · exact st.area.sub 120 8 (by decide)
  slot_step ip203f78 with [bp,bx,BitVec.add_assoc]
  · exact st.area.sub 88 8 (by decide)
  refine Cert.jump ip203f7c 0x203f99 (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [seeded,bump,bx,sp,bp,buf,ino,dir,h.curReg,h.ram]

theorem Copied.prepare (c : Copied x s ret y) (st : Stack s) (buf : Buffer x.regs[2])
    (name : NameBuf x.regs[9]) (caller : x.regs[7] = proc lm i)
    (ax : y.regs[0] = bump j) (nul : Terminated y.ram x.regs[2] j) (ne : j ≠ 0) :
    let b := memLoad y.ram x.regs[2] 8
    Cert (5 + (selectCost b + 6)) y (Ready x y s (startAt x.ram i b)) := by
  dsimp only
  refine (c.first buf ax nul).bind fun _ f => ?_
  exact (select c st buf caller f ne).bind fun _ r => seed c r st name

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
