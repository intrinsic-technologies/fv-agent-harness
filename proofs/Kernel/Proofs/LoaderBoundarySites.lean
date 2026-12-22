import Kernel.Proofs.LoaderBoundaryCert
import Kernel.Proofs.RandomRunLoad

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Form

theorem local_of_mem {op : Form} (h : ∀ (x : View) (m : Ram), Frame Inputs x.ram m → op.guard x →
    op.guard {x with ram := m} ∧ ∀ sample, op.eval {x with ram := m} sample = op.eval x sample) :
    Local op := by
  intro x y eq g
  have ey : y = {x with ram := y.ram} := by
    cases x; cases y
    obtain ⟨rfl,rfl,rfl,_⟩ := eq
    rfl
  rw [ey]
  exact h x _ eq.mem g

def load32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x8b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let v := memLoad x.ram (x.ea am k) 32
    ⟨x.pc+BitVec.ofNat 64 k,x.put (Direct.Form.operandReg rex r) (v.setWidth 64),x.flags,.none⟩

theorem load32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (load32X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have len : (load32X rex r am).bytes.length = k := by simp [load32X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h.direct hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  change (project s).put (Direct.Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
  rw [rd,ea]; rfl

theorem load32X_local (rex r am) : Local (load32X rex r am) := by
  apply local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  change Effect.mk _ (x.put (Direct.Form.operandReg rex r)
    ((memLoad m (x.ea am (3+am.tail.length)) 32).setWidth 64)) x.flags .none = _
  rw [rd]; rfl

def store32 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x89 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 32)⟩

theorem store32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (store32 r am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (store32 r am).bytes.length = k := by
    simp [store32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h.direct hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 32)).bus s.external = _
  rw [ea]; rfl

theorem store32_local (r am) : Local (store32 r am) :=
  local_of_mem fun _ _ _ g => ⟨g,fun _ => rfl⟩

end Form

theorem ip20817b : Site 0x20817b (Form.load32X 0x44 7 (.base 6 .none)) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20818d : Site 0x20818d (Form.load32X 0x44 4 (.base 6 (.d8 4))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip200e31 : Site 0x200e31 (Form.store32 1 (.rip 0xc3bd)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.LoaderBoundary
