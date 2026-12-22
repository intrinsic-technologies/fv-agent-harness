import Kernel.Proofs.NanoTimeSysForms

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def addLoad32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x03 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let dst := operandReg rex r
    let out := addSpec ((x.reg dst).setWidth 32) (memLoad x.ram (x.ea am k) 32)
    ⟨x.pc+BitVec.ofNat 64 k,x.put dst (out.1.setWidth 64),out.2.store x.flags,.none⟩

theorem addLoad32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (addLoad32X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have len : (addLoad32X rex r am).bytes.length = k := by
    simp [addLoad32X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.add_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc,Operand.read_reg32] at step
  let dst := operandReg rex r
  let out := fun t : BusCpu =>
    addSpec (((project t).reg dst).setWidth 32) (memLoad t.external (am.addrAt s k) 32)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadWriteOutputs s k dst out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC a.ready _,?_,?_,rfl,.memory "load"⟩
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
    change Vector.set s.GPR (gprIndex dst) (mergeGPR 32 (out s).1 s.GPR[gprIndex dst]) = _
    unfold out
    rw [mergeGPR_32,rd,ea]
    rfl
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
    change (out s).2.store s.RFLAGS = _
    unfold out
    rw [rd,ea]
    rfl

theorem addLoad32X_local (rex r am) : Local (addLoad32X rex r am) := by
  apply local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  simp only [addLoad32X,View.ea,View.reg,View.put] at rd ⊢
  rw [rd]

end Kernel.Proofs.Direct.Form

namespace Kernel.Proofs.Direct.ProcessRun.ExecPre
open X86Proofs
set_option autoImplicit false

theorem ip201a30 : Site 0x201a30 (Form.addLoad32X 0x44 5 (.rip 0xf0d9)) :=
  ⟨Form.addLoad32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.addLoad32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201b40 : Site 0x201b40 (Form.addLoad32X 0x44 5 (.rip 0xefc9)) :=
  ⟨Form.addLoad32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.addLoad32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun.ExecPre
