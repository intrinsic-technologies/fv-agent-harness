import Kernel.Proofs.SlotModel
import Kernel.Proofs.NetRunStores

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def store16X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x66 :: rex :: 0x89 :: am.modrm r :: am.tail
  book := record (4+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (4+am.tail.length)) 2
  eval x _ :=
    let k := 4+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a ((x.reg (Form.operandReg rex r)).setWidth 16)⟩

theorem store16X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store16X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 2 from g)
  have len : (store16X rex r am).bytes.length = k := by
    simp [store16X,k]; omega
  have sc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m16_r16_step s a [0x66,rex]
    (by simp [scanPrefix_66,hr.rexPrefix.scanPrefix]) (by simp)
    (by rw [sc]; exact hr.operand_size_osz s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (Form.operandReg rex r)).setWidth 16)).bus
    s.external = _
  rw [ea]; rfl

theorem store16X_local (rex r am) : Local (store16X rex r am) :=
  Form.local_of_mem fun _ _ _ g => ⟨g,fun _ => rfl⟩

theorem ip202fec : Site 0x202fec (store16X 0x46 6 (.sib 7 (some 12) 2 (.d32 0x308))) :=
  ⟨store16X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    store16X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
