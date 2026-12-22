import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.ByteMoves
import Kernel.Proofs.StoreRex

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def VerifiedLoad (op : Form) : Prop :=
  ∀ [Bindings] (s : BusCpu), CpuInput s → DmaBacked s.external.ram →
    Encoded s.RIP op.bytes → op.guard (project s) → ∀ sample,
    let d := op.eval (project s) sample
    d.write = .none ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = record op.bytes.length .load (fun _ => false) (eraseBus s) ∧ Realizes s t d

def StableLoad (op : Form) : Prop :=
  ∀ {x y}, Matches x y → op.guard x → op.guard y ∧
    (Frame Dma x.ram y.ram → ∀ s t, op.eval y s = op.eval x t)

structure LoadSite (pc : Addr) (op : Form) : Prop where
  checked : VerifiedLoad op
  stable : StableLoad op
  bytes : Encoded pc op.bytes

theorem readable [Bindings] {s : BusCpu} {a : Addr} {n : Nat}
    (backed : DmaBacked s.external.ram) (g : Inside Dma a n) : DataReadable s a n :=
  ⟨g.1,g.2.1,fun i hi => backed _ (g.byte i hi)⟩

def load (code : List UInt8) (len bits : Nat) (dst : BitVec 5) (am : AddrMode) : Form where
  bytes := code
  book := record len .load (fun _ => false)
  guard x := Inside Dma (x.ea am len) (bits / 8)
  eval x _ :=
    let v := memLoad x.ram (x.ea am len) bits
    ⟨x.pc + BitVec.ofNat 64 len,x.put dst (v.setWidth 64),x.flags,.none⟩

theorem stable (code len bits dst am) : StableLoad (load code len bits dst am) := by
  rintro ⟨pc,regs,flags,m⟩ ⟨pc',regs',flags',m'⟩ ⟨hpc,hr,hf,_⟩ guard
  change pc' = pc at hpc
  change regs' = regs at hr
  change flags' = flags at hf
  subst pc' regs' flags'
  refine ⟨guard,fun fr _ _ => ?_⟩
  let x : View := ⟨pc,regs,flags,m⟩
  have read := fr.load (a := x.ea am len) (n := bits) guard
  change Effect.mk _ (x.put dst ((memLoad m' (x.ea am len) bits).setWidth 64)) _ .none = _
  rw [read]
  rfl

def load32 (r : BitVec 3) (am : AddrMode) : Form :=
  load (0x8b :: am.modrm r :: am.tail) (2+am.tail.length) 32 (gprNumber 0 0 r) am

def load32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  load (rex :: 0x8b :: am.modrm r :: am.tail) (3+am.tail.length) 32 (Form.operandReg rex r) am

def load64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  load (rex :: 0x8b :: am.modrm r :: am.tail) (3+am.tail.length) 64 (Form.operandReg rex r) am

def read8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  load (rex :: 0x0f :: 0xb6 :: am.modrm r :: am.tail) (4+am.tail.length) 8
    (Form.operandReg rex r) am

theorem load32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : VerifiedLoad (load32 r am) := by
  intro inst s h backed hc g _
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  have len : (load32 r am).bytes.length = k := by
    simp [load32,load,k]; omega
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (readable backed guard)
  refine ⟨rfl,_,step,by rw [len]; rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
  rw [rd,ea]; rfl

theorem load32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    VerifiedLoad (load32X rex r am) := by
  intro inst s h backed hc g _
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  have len : (load32X rex r am).bytes.length = k := by
    simp [load32X,load,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact readable backed guard)
  simp only [sc] at step
  refine ⟨rfl,_,step,by rw [len]; rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
  rw [rd,ea]; rfl

theorem read8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    VerifiedLoad (read8X rex r am) := by
  intro inst s h backed hc g _
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have len : (read8X rex r am).bytes.length = k := by
    simp [read8X,load,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact readable backed guard)
  simp only [sc] at step
  refine ⟨rfl,_,step,by rw [len]; rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [rd,ea]; rfl

theorem load64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    VerifiedLoad (load64 rex r am) := by
  intro inst s h backed hc g _
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 8 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
  have len : (load64 rex r am).bytes.length = k := by
    simp [load64,load,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact readable backed guard)
  simp only [sc] at step
  refine ⟨rfl,_,step,by rw [len]; rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  let r' := Form.operandReg rex r
  change Vector.set s.GPR (gprIndex r')
    (mergeGPR 64 (memLoad s.external (am.addrAt s k) 64) s.GPR[gprIndex r']) = _
  rw [rd,ea,mergeGPR_64]
  change (project s).put r' (memLoad s.external.ram ((project s).ea am k) 64) =
    (project s).put r' ((memLoad s.external.ram ((project s).ea am k) 64).setWidth 64)
  rw [BitVec.setWidth_eq]

end Kernel.Proofs.Direct.NicAdmin
