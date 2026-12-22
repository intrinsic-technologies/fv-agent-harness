import Kernel.Proofs.Instruction

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def jcc (cc : BitVec 4) (disp : BitVec 8) : Form where
  bytes := jccOpcode8 cc :: immBytes 8 disp
  book := record 2 .pure (fun f => condHolds cc (StatusFlags.ofRFLAGS f))
  guard x := condHolds cc (StatusFlags.ofRFLAGS x.flags) = true →
    (x.pc+2+disp.signExtend 64).toNat < 2^30
  eval x _ := ⟨if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
      x.pc+2+disp.signExtend 64 else x.pc+2,x.regs,x.flags,.none⟩

theorem taken (s : BusCpu) (h : IRQ.Quiet s) (yes : Bool) (p q : Addr) :
    Realizes s (afterStep s 2 fun t => branchState t yes p q)
      ⟨if yes then q else p,s.GPR,s.RFLAGS,.none⟩ := by
  cases yes
  · exact ⟨rfl,advancePC h p,rfl,rfl,rfl,.same⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,.same⟩

theorem book_branch (s : BusCpu) (cc : BitVec 4) (d : BitVec 8) :
    residue (afterStep s 2 fun t => branchState t (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS))
      (BitVec.add s.RIP 2#64) (BitVec.add (BitVec.add s.RIP 2#64) (d.signExtend 64))) = (jcc cc d).book (eraseBus s) := by
  change _ = residue {afterFetches (beforeFetch (eraseBus s)) 3 with
    Branch_Taken := condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS), Next_IP := BitVec.add s.RIP 2#64}
  cases condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) <;> rfl

theorem jcc_ok (cc : BitVec 4) (disp : BitVec 8) : Verified (jcc cc disp) := by
  intro inst _ _ s h _ hc g
  have a := h.armed
  have step := IRQ.Library.X86Proofs.jcc_rel8_step s a cc disp
    (encodedAt h hc) hc.low g
  exact ⟨trivial,_,step,book_branch s cc disp,taken _ a.ready _ _ _⟩

def nop (pre : List UInt8) (am : AddrMode) : Form where
  bytes := pre ++ 0x0f :: 0x1f :: am.modrm 0 :: am.tail
  book := record (nopMemLen pre am) .pure (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc+BitVec.ofNat 64 (nopMemLen pre am),x.regs,x.flags,.none⟩

theorem nop_ok (pre : List UInt8) (am : AddrMode) (hp : ∀ p ∈ pre, NopPrefix p)
    (hl : pre.length ≤ 7) (hv : am.Valid) (hb : am.rexB = 0) (hx : am.rexX = 0) :
    Verified (nop pre am) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have len : (nop pre am).bytes.length = nopMemLen pre am := by
    simp [nop,nopMemLen]; omega
  have step := IRQ.Library.X86Proofs.nop_m_step s a pre hp hl am hv hb hx
    (encodedAt h hc) (len ▸ hc.low)
  exact ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,rfl,.same⟩

end Kernel.Proofs.Direct.Form
