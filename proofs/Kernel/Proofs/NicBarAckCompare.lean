import Kernel.Proofs.NicBarAckGuard
import Kernel.Proofs.DwordCompareShared

namespace Kernel.Proofs.Direct.NicBar.Ack
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open EntryRestore.Nic.Link (Output slot)
open LoaderBoundary.Direction (Guard mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {p fall : Addr} {v : View} {d : BitVec 32}

theorem statusGuard (cmp : Site p (Form.cmp32 0xfa 2))
    (jump : Site (p+3) (Form.jcc32 5 d)) (target : p+3+6+d.signExtend 64 = 0x208ed0)
    (next : p+3+6 = fall) (ip : v.pc = p) (status : v.regs[2] = 1 ∨ v.regs[2] = 2) :
    Guard 2 v (Output (if v.regs[2] ≠ 2 then 0x208ed0 else fall) v.regs v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite cmp (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Guard 1 ⟨p+3,v.regs,(cmpSpec (v.regs[2].setWidth 32) 2).store v.flags,v.ram⟩ _
  refine .issue (mark _ _ _ (payloadSite jump (show 0 < 6 by decide)
    (show (some 0x0f : Option UInt8) ≠ some 0x55 by decide)) (fun _ _ => rfl))
    rfl ?_ (fun _ => .nil) fun _ => .done ⟨?_,rfl,rfl⟩
  · intro _
    change (p+3+6+d.signExtend 64).toNat < 2^30
    rw [target]
    decide
  · change (if condHolds 5 (StatusFlags.ofRFLAGS
        ((cmpSpec (v.regs[2].setWidth 32) 2).store v.flags)) then p+3+6+d.signExtend 64
        else p+3+6) = _
    rw [target,next]
    simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',
      beq_eq_false_iff_ne,Ne,statusEq _ status]

def wordFlags (v : View) := (cmpSpec (memLoad v.ram 0x123ffa4 32) 0).store v.flags

private theorem loadGuard {Q : View → Prop}
    (site : Site p (ProcessRun.cmpDword (.base 5 (.d8 0xd4)) 0))
    (ip : v.pc = p) (bp : v.regs[5] = 0x123ffd0)
    (last : Guard 1 ⟨p+4,v.regs,wordFlags v,v.ram⟩ Q) :
    Guard 2 v Q := by
  have ea : slot v.regs = 0x123ffa4 := by rw [slot,bp]; decide
  refine .issue (mark _ _ _ (payloadSite site (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (slot v.regs) 4
    rw [ea]
    direct_guard []
  · change Guard 1 ⟨v.pc+4,v.regs,
      (cmpSpec (memLoad v.ram (slot v.regs) 32) 0).store v.flags,v.ram⟩ _
    rw [ip,ea]
    exact last

theorem firstWord (ip : v.pc = 0x209287) (bp : v.regs[5] = 0x123ffd0) :
    Guard 2 v (Output (if memLoad v.ram 0x123ffa4 32 = 0 then 0x20928d else 0x2092b0)
      v.regs v.ram) := by
  apply loadGuard DwordCompare.ip209287 ip bp
  refine LoaderBoundary.Direction.Checked.NicExec.GuardCert.jcc
    (mark _ _ _ (payloadSite ip20928b (by decide) (by decide)) (fun _ _ => rfl))
    0x2092b0 0x20928d (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [wordFlags,StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',
    beq_eq_false_iff_ne,Ne,ite_not]

theorem secondWord (ip : v.pc = 0x2093de) (bp : v.regs[5] = 0x123ffd0) :
    Guard 2 v (Output (if memLoad v.ram 0x123ffa4 32 = 0 then 0x208ed0 else 0x2093e8)
      v.regs v.ram) := by
  apply loadGuard DwordCompare.ip2093de ip bp
  have target : 0x2093e2#64 + 6 + (0xfffffae8#32).signExtend 64 = 0x208ed0 := by decide +kernel
  refine .issue (mark _ _ _ (payloadSite ip2093e2 (by decide) (by decide))
    (fun _ _ => rfl)) rfl ?_ (fun _ => .nil) fun _ => .done ⟨?_,rfl,rfl⟩
  · intro _
    change (0x2093e2#64 + 6 + (0xfffffae8#32).signExtend 64).toNat < 2^30
    rw [target]
    decide
  · change (if condHolds 4 (StatusFlags.ofRFLAGS (wordFlags v)) then
        0x2093e2#64 + 6 + (0xfffffae8#32).signExtend 64 else 0x2093e8) = _
    simp only [target,wordFlags,StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq]

end Kernel.Proofs.Direct.NicBar.Ack
