import Kernel.Proofs.ZeroSites

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Dma (p : Addr) := c6iMetalLayout.nicDma.contains p

def DmaBacked (m : Ram) := ∀ p, Dma p → (peek m p).isSome

theorem Dma.bounds {p : Addr} (h : Dma p) :
    0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 := h

theorem DmaBacked.writable [Bindings] {s : BusCpu} {a : Addr} {n : Nat}
    (h : DmaBacked s.external.ram) (g : Inside Dma a n) : DataWritable s a n :=
  ⟨g.1,⟨g.2.1,fun i hi => h _ (g.byte i hi)⟩,g.apart fun _ hp hit => by
    have area := hp.area
    have := hit.bounds
    unfold BootPT.area at area
    omega⟩

def DmaWrite : Write → Prop
  | .none => False
  | .store (n := n) a _ => Inside Dma a (n/8)

def DmaVerified (op : Form) : Prop :=
  ∀ [Bindings] (s : BusCpu), CpuInput s → DmaBacked s.external.ram →
    Encoded s.RIP op.bytes → op.guard (project s) → ∀ sample,
    let d := op.eval (project s) sample
    DmaWrite d.write ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (eraseBus s) ∧ Realizes s t d

structure DmaSite (pc : Addr) (op : Form) : Prop where
  checked : DmaVerified op
  stable : Local op
  bytes : Encoded pc op.bytes
  trace : BootPair.TraceStable op

def dma32 (r : BitVec 3) (am : AddrMode) : Form :=
  {Form.store32 r am with guard := fun x => Inside Dma (x.ea am (2+am.tail.length)) 4}

def dmaImm (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form :=
  {Form.storeImm rex am v with guard := fun x => Inside Dma (x.ea am (7+am.tail.length)) 8}

theorem dma32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : DmaVerified (dma32 r am) := by
  intro inst s h backed hc g _
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 4 from g)
  have len : (dma32 r am).bytes.length = k := by
    simp [dma32,Form.store32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (backed.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 32)).bus s.external = _
  rw [ea]; rfl

theorem dmaImm_ok (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    DmaVerified (dmaImm rex am v) := by
  intro inst s h backed hc g _
  let k := 7+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 8 from g)
  have len : (dmaImm rex am v).bytes.length = k := by
    simp [dmaImm,Form.storeImm,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m64_imm32_step s a rex hr am hv hx hb v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (backed.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 64)).bus s.external = _
  rw [ea]; rfl

theorem dma206f70 : DmaSite 0x206f70 (dmaImm 0x48 (.sib 0 (some 1) 3 .none) 0) :=
  ⟨dmaImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   ZeroPage.ip206f70.bytes,ZeroPage.ip206f70.trace⟩

theorem dma209de3 : DmaSite 0x209de3 (dma32 2 (.sib 0 (some 1) 2 .none)) :=
  ⟨dma32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem dma209fb0 : DmaSite 0x209fb0 (dma32 0 (.abs (some 1) 2 0x1609000)) :=
  ⟨dma32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.FlowCert
