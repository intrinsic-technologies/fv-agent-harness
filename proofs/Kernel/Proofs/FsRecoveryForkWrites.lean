import Kernel.Proofs.BranchJump
import Kernel.Proofs.StoreSmall
import Kernel.Proofs.MemoryExtra
import X86Proofs.Instructions.Inc.Generated.M.Step

namespace Kernel.Proofs.Direct.FsRecovery.Fork
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

irq_rule X86Proofs.inc_m_step

def storeImm32 (am : AddrMode) (v : BitVec 32) : Form where
  bytes := 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (6+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (6+am.tail.length)) 4
  eval x _ :=
    let k := 6+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 32)⟩

theorem storeImm32_ok (am : AddrMode) (v : BitVec 32) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (storeImm32 am v) := by
  intro inst _ _ s h _ hc g
  let k := 6+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (storeImm32 am v).bytes.length = k := by simp [storeImm32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m32_imm32_step s a [] (by simp) (by decide)
    rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 32)).bus s.external = _
  rw [ea]; rfl

theorem storeImm32_local (am v) : Local (storeImm32 am v) :=
  Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def incMem32 (am : AddrMode) : Form where
  bytes := 0xff :: am.modrm 0 :: am.tail
  book := record (2+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    let a := x.ea am k
    let out := incSpec (StatusFlags.ofRFLAGS x.flags) (memLoad x.ram a 32)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem incMem32_ok (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (incMem32 am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (incMem32 am).bytes.length = k := by simp [incMem32,k]; omega
  have step := IRQ.Library.X86Proofs.inc_m_step s a [] (by simp) (by decide) 32 (.inr rfl)
    rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (h.writable guard) (h.writable guard).mem
  let addr := am.addrAt s k
  let out := fun t : BusCpu => incSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    ((Operand.mem addr : Operand 32).read t)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 0 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · change (incSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 32)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 0 _) ?_
    apply Eq.trans (bus_write _ _ _)
    change (Write.store (am.addrAt s k) (incSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 32)).1).bus s.external = _
    rw [rd,ea]; rfl

theorem incMem32_local (am) : Local (incMem32 am) := by
  apply Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (2+am.tail.length)) 4 := g
  have rd := h.load (a := x.ea am (2+am.tail.length)) (n := 32) (guard.mono fun _ => .inl)
  refine ⟨g,fun _ => ?_⟩
  simp only [incMem32]
  erw [rd]; rfl

theorem ip208626 : Site 0x208626 (Form.jmp8 0x1c) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip208630 : Site 0x208630 (storeImm32 (.sib 7 (some 0) 2 (.d32 0x308)) 0) :=
  ⟨storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, storeImm32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20866f : Site 0x20866f (incMem32 (.abs (some 1) 3 0x211d60)) :=
  ⟨incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl, incMem32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip208676 : Site 0x208676 (Form.jmp8 0xc3) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FsRecovery.Fork
