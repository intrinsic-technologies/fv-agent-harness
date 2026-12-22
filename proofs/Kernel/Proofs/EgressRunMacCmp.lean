import X86Proofs.Instructions.Cmp.Generated.R8M8.Step
import Kernel.Proofs.Loop
import Kernel.Proofs.SlotModelCertificate

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.cmp_r8_m8_step_data

def compareByte (pre : List UInt8) (r : BitVec 5) (am : AddrMode) : Form where
  bytes := pre ++ 0x3a :: am.modrm 0 :: am.tail
  book := record (pre.length+2+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (pre.length+2+am.tail.length)) 1
  eval x _ :=
    let k := pre.length+2+am.tail.length
    let a := x.ea am k
    ⟨x.pc+bump k,x.regs,(cmpSpec ((x.reg r).setWidth 8) (memLoad x.ram a 8)).store x.flags,.none⟩

theorem compareByte_local (pre r am) : Local (compareByte pre r am) := by
  apply Form.local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (pre.length+2+am.tail.length)) (n := 8) g
  refine ⟨g,fun _ => ?_⟩
  simp only [compareByte]
  erw [rd]
  rfl

theorem compareByte_ok (pre : List UInt8) (r : BitVec 5) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (encoding : (pre = [] ∧ r = 0) ∨ (pre = [0x44] ∧ r = 8)) :
    Verified (compareByte pre r am) := by
  intro inst _ _ s h _ hc g
  let k := pre.length+2+am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 1 from g)
  have low := hc.low
  have len : (compareByte pre r am).bytes.length = k := by simp [compareByte,k]; omega
  rw [len] at low
  let flags := fun t : BusCpu => cmpSpec (t.GPR[gprIndex r].setWidth 8)
    (memLoad t.external (am.addrAt s k) 8)
  have step : X86.Machine.step s = some (.next (afterStep s k fun t =>
      writeFlagsOutputs (dataAccess t "load") (flags t) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 k)))) := by
    rcases encoding with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact IRQ.Library.X86Proofs.cmp_r8_m8_step_data s h.armed [] (by simp) (by decide)
        rfl rfl rfl 0 (.inr (by change (0 : Nat) < 4; decide)) am hv (AddrContext.legacy s.DS am hx hb).toSeg
        (encodedAt h hc) low (h.readable guard)
    · have hr : RexPrefix (0x44 : UInt8).toBitVec := by unfold RexPrefix; decide
      have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
      have raw := IRQ.Library.X86Proofs.cmp_r8_m8_step_data s h.armed [0x44]
        (by simpa using hr.scanPrefix) (by decide)
        (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl)
        0 (.inl (by rw [sc]; rfl)) am hv
        (by rw [sc]; exact (AddrContext.rex s.DS (0x44 : UInt8).toBitVec am hx.symm hb.symm).toSeg)
        (encodedAt h hc) low (by rw [sc]; exact h.readable guard)
      simp only [sc] at raw
      exact raw
  refine ⟨trivial,_,step,rfl,?_,advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · change (flags s).store s.RFLAGS = _
    unfold flags
    rw [BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1,ea]
    rfl

theorem ip206536 : Site 0x206536 (compareByte [] 0 (.base 7 .none)) :=
  ⟨compareByte_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl (.inl ⟨rfl,rfl⟩),
    compareByte_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206560 : Site 0x206560 (compareByte [0x44] 8 (.sib 7 (some 0) 0 (.d8 2))) :=
  ⟨compareByte_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl (.inr ⟨rfl,rfl⟩),
    compareByte_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206578 : Site 0x206578 (compareByte [] 0 (.base 7 (.d8 6))) :=
  ⟨compareByte_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl (.inl ⟨rfl,rfl⟩),
    compareByte_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2065a0 : Site 0x2065a0 (compareByte [0x44] 8 (.sib 7 (some 0) 0 (.d8 7))) :=
  ⟨compareByte_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl (.inr ⟨rfl,rfl⟩),
    compareByte_local _ _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
