import Kernel.Proofs.ColdGuardSlotFcntlSites
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.EntryRestoreNicRules

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.and_r8_imm8_rex_step

def read8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x0f :: 0xb6 :: am.modrm r :: am.tail
  book := record (4+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (4+am.tail.length)) 1
  eval x _ :=
    let k := 4+am.tail.length
    let v := memLoad x.ram (x.ea am k) 8
    ⟨x.pc+BitVec.ofNat 64 k,x.put (Form.operandReg rex r) (v.setWidth 64),x.flags,.none⟩

theorem read8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (read8X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have len : (read8X rex r am).bytes.length = k := by
    simp [read8X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [rd,ea]; rfl

theorem read8X_local (rex r am) : Local (read8X rex r am) := by
  apply Form.local_of_mem
  intro x m fr g
  have rd := fr.load (a := x.ea am (4+am.tail.length)) (n := 8) g
  refine ⟨g,fun _ => ?_⟩
  change Effect.mk (x.pc + BitVec.ofNat 64 (4+am.tail.length))
    (x.put (Form.operandReg rex r) ((memLoad m (x.ea am (4+am.tail.length)) 8).setWidth 64))
    x.flags .none = _
  rw [rd]; rfl

def andCL : Form :=
  Direct.PrepParams.byteAlu [0x80,0xe1,1] 1 1 fun x q =>
    andSpec (oracleBit q) (x.regs[1].setWidth 8) 1

def andR15 : Form :=
  Direct.PrepParams.byteAlu [0x41,0x80,0xe7,2] 15 1 fun x q =>
    andSpec (oracleBit q) (x.regs[15].setWidth 8) 2

theorem andCL_ok : Verified andCL := by
  apply PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_r8_imm8_step s h 0xe1 1 rfl rfl (by decide) hc lo

theorem andR15_ok : Verified andR15 := by
  apply PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_r8_imm8_rex_step s h 0x41 0xe7 2 (by unfold RexPrefix; decide)
    rfl rfl hc lo

theorem andAl_ok : Verified (Direct.EntryRestore.Nic.andAl 2) := by
  apply PrepParams.RegStep.direct
  apply Direct.PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_al_imm8_step s h 2 hc lo

theorem ip202f0c : Site 0x202f0c (Direct.FsRecovery.Form16.test8 [] (.sib 7 (some 6) 2 (.d32 0x30a)) 3) :=
  ⟨FsRecovery.Form16.test8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.FsRecovery.Form16.test8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f14 : Site 0x202f14 (Direct.PrepCert.Form.setByte 5 0xc0) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByte_raw _ _ rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f4c : Site 0x202f4c (Form.read8 0 (.sib 7 (some 6) 2 (.d32 0x30a))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.read8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f54 : Site 0x202f54 (Direct.EntryRestore.Nic.andAl 2) :=
  ⟨andAl_ok,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f56 : Site 0x202f56 (andCL) :=
  ⟨andCL_ok,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f59 : Site 0x202f59 (Direct.PrepCert.Form.orBytes 0xc1) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.orBytes_raw _ rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f5b : Site 0x202f5b (Form.store8 1 (.sib 7 (some 6) 2 (.d32 0x30a))) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
    Form.store8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202f91 : Site 0x202f91 (read8X 0x44 7 (.sib 7 (some 1) 2 (.d32 0x30a))) :=
  ⟨read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    read8X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202fe5 : Site 0x202fe5 (andR15) :=
  ⟨andR15_ok,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202fe9 : Site 0x202fe9 (Direct.PrepCert.Form.orBytesX 0x45 0xef) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.orBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202ff5 : Site 0x202ff5 (Form.store8X 0x46 7 (.sib 7 (some 12) 2 (.d32 0x30a))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store8X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
