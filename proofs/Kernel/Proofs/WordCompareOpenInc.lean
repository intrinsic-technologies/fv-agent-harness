import Kernel.Proofs.FsRecoveryForkWrites
import Kernel.Proofs.SlotModelCertificate

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

def incMem32X (rex : UInt8) (am : AddrMode) : Form where
  bytes := rex :: 0xff :: am.modrm 0 :: am.tail
  book := record (3+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := incSpec (StatusFlags.ofRFLAGS x.flags) (memLoad x.ram a 32)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem incMem32X_ok (rex : UInt8) (am : AddrMode) (hr : RexNoWPrefix rex.toBitVec)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (incMem32X rex am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (incMem32X rex am).bytes.length = k := by simp [incMem32X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.inc_m_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
    (by rw [sc]; exact (h.writable guard).mem)
  simp only [sc] at step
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

theorem incMem32X_local (rex am) : Local (incMem32X rex am) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (3+am.tail.length)) 4 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 32) (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [incMem32X]
  erw [rd]; rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Open
