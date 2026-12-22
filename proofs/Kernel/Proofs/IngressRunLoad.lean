import Kernel.Proofs.FsRecoveryForms
import Kernel.Proofs.HighCertSlotForms

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Schedule.SlotMem SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Low (m : Ram) (a p : Addr) (n : Nat) : Prop where
  eq : a = p
  bounds : Inside HighCert.Readable p n
  present : ∀ i < n, (peek m (p + bump i)).isSome

variable {m : Ram} {p a : Addr} {n : Nat} {D : Addr → Prop}

theorem Low.read (h : Low m a p n) : HighCert.Read m a p n :=
  ⟨.inr ⟨h.eq,h.bounds⟩,h.present⟩

theorem Low.data [Bindings] {s : BusCpu} (h : Low s.external.ram a p n) :
    DataReadable s a n := by
  rw [h.eq]
  exact ⟨h.bounds.1,h.bounds.2.1,h.present⟩

def fetch (p : Addr) (code : List UInt8) (len bits : Nat) (dst : BitVec 5) (am : AddrMode) :
    Form where
  bytes := code
  book := record len .load (fun _ => false)
  guard x := Low x.ram (x.ea am len) p (bits/8)
  eval x _ := ⟨x.pc + bump len,x.put dst ((memLoad x.ram p bits).setWidth 64),x.flags,.none⟩

theorem fetch_local (code len bits dst am)
    (stable : ∀ i < bits/8, HighCert.Dma (p + bump i) → D (p + bump i)) :
    HighCert.Local D (fetch p code len bits dst am) := by
  apply HighCert.Form.local_of_mem
  intro x m fr g
  change Low x.ram (x.ea am len) p (bits/8) at g
  have other := g.read.transfer (fun _ => id) stable fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  simp only [fetch,View.put,HighCert.Region.load (n := bits) g.read stable fr]

theorem fetch_present (p code len bits dst am) :
    HighCert.LocalPresent (fetch p code len bits dst am) := by
  intro x m fr g
  change Low x.ram (x.ea am len) p (bits/8) at g
  have other := g.read.replay (fun _ => id) fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  simp only [fetch,View.put,HighCert.Region.value (n := bits) g.read fr]

def read32 (p : Addr) (r : BitVec 3) (am : AddrMode) : Form :=
  fetch p (0x8b :: am.modrm r :: am.tail) (2+am.tail.length) 32 (gprNumber 0 0 r) am

def read16 (p : Addr) (r : BitVec 3) (am : AddrMode) : Form :=
  fetch p (0x0f :: 0xb7 :: am.modrm r :: am.tail) (3+am.tail.length) 16 (gprNumber 0 0 r) am

def read8 (p : Addr) (r : BitVec 3) (am : AddrMode) : Form :=
  fetch p (0x0f :: 0xb6 :: am.modrm r :: am.tail) (3+am.tail.length) 8 (gprNumber 0 0 r) am

def read8X (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  fetch p (rex :: 0x0f :: 0xb6 :: am.modrm r :: am.tail) (4+am.tail.length) 8
    (Form.operandReg rex r) am

theorem read32_ok (p : Addr) (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : SlotModel.HighCert.Verified (read32 p r am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 4 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 (by rw [guard.eq]; exact guard.bounds.1)
  have len : (read32 p r am).bytes.length = k := by
    simp [read32,fetch,k]; omega
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (SlotModel.encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) (guard.data (s := s))
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
  rw [rd,guard.eq]; rfl

theorem read16_ok (p : Addr) (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : SlotModel.HighCert.Verified (read16 p r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 2 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 2 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 16 (by rw [guard.eq]; exact guard.bounds.1)
  have len : (read16 p r am).bytes.length = k := by simp [read16,fetch,k]; omega
  have step := IRQ.Library.X86Proofs.movzx_r32_m16_step_data s a [] (by simp) (by decide)
    rfl rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (SlotModel.encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) (guard.data (s := s))
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 16).setWidth 64) = _
  rw [rd,guard.eq]; rfl

theorem read8_ok (p : Addr) (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : SlotModel.HighCert.Verified (read8 p r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 1 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 (by rw [guard.eq]; exact guard.bounds.1)
  have len : (read8 p r am).bytes.length = k := by
    simp [read8,fetch,k]; omega
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (SlotModel.encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) (guard.data (s := s))
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [rd,guard.eq]; rfl

theorem read8X_ok (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    SlotModel.HighCert.Verified (read8X p rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 1 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 (by rw [guard.eq]; exact guard.bounds.1)
  have len : (read8X p rex r am).bytes.length = k := by
    simp [read8X,fetch,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (SlotModel.encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact guard.data (s := s))
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [rd,guard.eq]; rfl

def read16X (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  fetch p (rex :: 0x0f :: 0xb7 :: am.modrm r :: am.tail) (4+am.tail.length) 16
    (Form.operandReg rex r) am

theorem read16X_ok (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    SlotModel.HighCert.Verified (read16X p rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 2 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 2 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 16 (by rw [guard.eq]; exact guard.bounds.1)
  have len : (read16X p rex r am).bytes.length = k := by
    simp [read16X,fetch,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r32_m16_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; exact hr.rex_w s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (SlotModel.encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact guard.data (s := s))
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 16).setWidth 64) = _
  rw [rd,guard.eq]; rfl

def read32X (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  fetch p (rex :: 0x8b :: am.modrm r :: am.tail) (3+am.tail.length) 32
    (Form.operandReg rex r) am

theorem read32X_ok (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    SlotModel.HighCert.Verified (read32X p rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 4 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 (by rw [guard.eq]; exact guard.bounds.1)
  have len : (read32X p rex r am).bytes.length = k := by
    simp [read32X,fetch,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (SlotModel.encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact guard.data (s := s))
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
  rw [rd,guard.eq]; rfl

end Kernel.Proofs.Direct.IngressFilter
