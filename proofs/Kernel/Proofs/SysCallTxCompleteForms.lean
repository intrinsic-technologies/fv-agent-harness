import Kernel.Proofs.NetRunTest
import Kernel.Proofs.WordCompareRaw
import Kernel.Proofs.PrepParamsRules
import Kernel.Proofs.FsRecoveryForkWrites
import X86Proofs.Instructions.Inc.Generated.M.Step

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.IngressFilter (Low)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

irq_rule X86Proofs.inc_m16_step

def incMem16 (am : AddrMode) : Form where
  bytes := 0x66 :: 0xff :: am.modrm 0 :: am.tail
  book := record (3+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 2
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := incSpec (StatusFlags.ofRFLAGS x.flags) (memLoad x.ram a 16)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem incMem16_ok (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (incMem16 am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 2 from g)
  have len : (incMem16 am).bytes.length = k := by simp [incMem16,k]; omega
  have step := IRQ.Library.X86Proofs.inc_m16_step s a [0x66]
    (by simpa using scanPrefix_66) (by simp) rfl rfl rfl rfl am hv
    (AddrContext.osz _ am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (h.writable guard) (h.writable guard).mem
  let addr := am.addrAt s k
  let out := fun t : BusCpu => incSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    ((Operand.mem addr : Operand 16).read t)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 16 guard.1
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 0 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · change (incSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 16)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 0 _) ?_
    apply Eq.trans (bus_write _ _ _)
    change (Write.store (am.addrAt s k) (incSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 16)).1).bus s.external = _
    rw [rd,ea]; rfl

theorem incMem16_local (am) : Local (incMem16 am) := by
  apply Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (3+am.tail.length)) 2 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 16) (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [incMem16]
  erw [rd]; rfl

def cmpProbe (p : Addr) (code : List UInt8) (k bits : Nat) (am : AddrMode) (v : BitVec bits) :
    Form where
  bytes := code
  book := record k .load (fun _ => false)
  guard x := Low x.ram (x.ea am k) p (bits/8)
  eval x _ :=
    let f := cmpSpec (memLoad x.ram p bits) v
    ⟨x.pc+bump k,x.regs,f.store x.flags,.none⟩

theorem cmpProbe_local (p code k bits am v) :
    Direct.HighCert.Local (fun _ => True) (cmpProbe p code k bits am v) := by
  apply Direct.HighCert.Form.local_of_mem
  intro x m fr g
  change Low x.ram (x.ea am k) p (bits/8) at g
  have stable : ∀ i < bits/8, Direct.HighCert.Dma (p+bump i) → True := fun _ _ _ => trivial
  have other := g.read.transfer (fun _ => id) stable fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  simp only [cmpProbe,Direct.HighCert.Region.load (n := bits) g.read stable fr]

theorem cmpProbe_present (p code k bits am v) :
    Direct.HighCert.LocalPresent (cmpProbe p code k bits am v) := by
  intro x m fr g
  change Low x.ram (x.ea am k) p (bits/8) at g
  have other := g.read.replay (fun _ => id) fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  simp only [cmpProbe,Direct.HighCert.Region.value (n := bits) g.read fr]

def cmp16X (p : Addr) (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form :=
  cmpProbe p (0x66 :: rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v))
    (5+am.tail.length) 16 am (v.signExtend 16)

theorem cmp16X_ok (p : Addr) (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    HighCert.Verified (cmp16X p rex am v) := by
  intro inst tick _ s h _ hc g
  let k := 5+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 2 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 2 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 16
    (by rw [guard.eq]; exact guard.bounds.1)
  have len : (cmp16X p rex am v).bytes.length = k := by simp [cmp16X,cmpProbe,k]; omega
  have sc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m16_imm8_step s a [0x66,rex]
    (by simp [scanPrefix_66,hr.rexPrefix.scanPrefix]) (by simp)
    (by rw [sc]; exact hr.operand_size_osz s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg) v
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact guard.data (s := s))
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,?_,advancePC a.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · change (cmpSpec (memLoad s.external (am.addrAt s k) 16) (v.signExtend 16)).store
      s.RFLAGS = _
    rw [rd,guard.eq]; rfl

def cmp8X (p : Addr) (rex : UInt8) (am : AddrMode) (v : UInt8) : Form :=
  cmpProbe p (rex :: 0x80 :: am.modrm 7 :: (am.tail ++ [v])) (4+am.tail.length) 8 am
    (v.toBitVec.signExtend 8)

theorem cmp8X_ok (p : Addr) (rex : UInt8) (am : AddrMode) (v : UInt8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    HighCert.Verified (cmp8X p rex am v) := by
  intro inst tick _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 1 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8
    (by rw [guard.eq]; exact guard.bounds.1)
  have len : (cmp8X p rex am v).bytes.length = k := by simp [cmp8X,cmpProbe,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.cmp_m8_imm8_step s a [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact guard.data (s := s))
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,?_,advancePC a.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · change (cmpSpec (memLoad s.external (am.addrAt s k) 8) (v.toBitVec.signExtend 8)).store
      s.RFLAGS = _
    rw [rd,guard.eq]; rfl

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
