import Kernel.Proofs.NetRunStores

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open NetRun FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def store16 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x66 :: 0x89 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 2
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 16)⟩

theorem store16_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (store16 r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 2 from g)
  have len : (store16 r am).bytes.length = k := by
    simp [store16,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m16_r16_step s a [0x66]
    (by simp [scanPrefix_66]) (by decide) rfl rfl rfl rfl r am hv
    (AddrContext.osz s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 16)).bus s.external = _
  rw [ea]; rfl

theorem ip209153 : DmaSite 0x209153 (dmaImm16X 0x41 (.sib 15 (some 2) 0 (.d32 0xfffff000)) 0x800) :=
  ⟨dmaImm16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip20915e : DmaSite 0x20915e (dma16X 0x41 1 (.sib 15 (some 2) 0 (.d32 0xfffff004))) :=
  ⟨dma16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip209167 : DmaSite 0x209167 (dma32X 0x41 0 (.sib 15 (some 2) 0 (.d32 0xfffff008))) :=
  ⟨dma32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip20916f : DmaSite 0x20916f (dmaImm16X 0x41 (.sib 15 (some 2) 0 (.d32 0xfffff00c)) 0) :=
  ⟨dmaImm16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip20918f : DmaSite 0x20918f (dma8X 0x41 7 (.sib 15 (some 2) 0 (.d32 0xfffff003))) :=
  ⟨dma8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip209199 : Site 0x209199 (store16 6 (.rip 0x42184a)) :=
  ⟨store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicBar
