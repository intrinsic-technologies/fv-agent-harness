import Kernel.Proofs.NicBarLinkSites
import Kernel.Proofs.NicBarAckPlan

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open LoaderBoundary.Direction (Guard mark)
open EntryRestore.Nic.Link (Output)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def limit : Nat := 100000000
def elapsed (v : View) : Addr := v.regs[0] - memLoad v.ram 0x123ff58 64
def elapsedRegs (v : View) := Vector.set v.regs 0 (elapsed v)
def timedOut (v : View) : Bool := decide (999999999 < (elapsed v).toNat)
def advance (r : Regs) (n : Nat) :=
  Vector.set (Vector.set r 12 (bump (n+1))) 0 ((r[3].setWidth 32).setWidth 64)

variable {v : View} {n : Nat}

theorem timeoutGuard (ip : v.pc = 0x209292) (bp : v.regs[5] = 0x123ffd0) :
    Guard 3 v (Output (if timedOut v then 0x2092b0 else 0x20929e) (elapsedRegs v) v.ram) := by
  have ea : v.regs[5] + (0x88#8).signExtend 64 = 0x123ff58 := by rw [bp]; decide
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite ip209292 (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (v.regs[5] + (0x88#8).signExtend 64) 8
    rw [ea]
    direct_guard []
  · let sub := subSpec v.regs[0] (memLoad v.ram (v.regs[5]+(0x88#8).signExtend 64) 64)
    change Guard 2 ⟨0x209296,Vector.set v.regs 0 sub.1,sub.2.store v.flags,v.ram⟩ _
    have value : sub.1 = elapsed v := by unfold sub; rw [ea]; rfl
    rw [value]
    refine .issue (mark _ _ _ (payloadSite ip209296 (by decide) (by decide))
      (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
    change Guard 1 ⟨0x20929c,elapsedRegs v,
      (cmpSpec (elapsedRegs v)[0] 999999999).store (sub.2.store v.flags),v.ram⟩ _
    refine LoaderBoundary.Direction.Checked.NicExec.GuardCert.jcc
      (mark _ _ _ (payloadSite ip20929c (by decide) (by decide)) (fun _ _ => rfl))
      0x2092b0 0x20929e (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
    simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,elapsedRegs,Vector.getElem_set_self]
    rfl

theorem nextBudget (n : Nat) (before : n < limit) :
    ((bump n).setWidth 32 + 1#32).setWidth 64 = bump (n+1) := by
  unfold limit at before
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide)]
  change (BitVec.ofNat 32 n + BitVec.ofNat 32 1).setWidth 64 = _
  rw [← BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  rfl

theorem lastBudget (before : n < limit) :
    (bump (n+1)).setWidth 32 = 0x5f5e100 ↔ n+1 = limit := by
  unfold limit at *
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide)]
  constructor
  · intro eq
    have h := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · intro eq
    rw [eq]
    rfl

theorem advanceGuard (ip : v.pc = 0x20929e) (count : v.regs[12] = bump n) (before : n < limit) :
    Guard 4 v (Output (if n+1 = limit then 0x2092b0 else 0x2091e4) (advance v.regs n) v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite ip20929e (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  let inc := incSpec (StatusFlags.ofRFLAGS v.flags) (v.regs[12].setWidth 32)
  let r := Vector.set v.regs 12 (bump (n+1))
  change Guard 3 ⟨0x2092a1,Vector.set v.regs 12 (inc.1.setWidth 64),inc.2.store v.flags,v.ram⟩ _
  have val : inc.1.setWidth 64 = bump (n+1) := by
    change ((v.regs[12].setWidth 32 + 1#32).setWidth 64) = _
    rw [count,nextBudget n before]
  rw [val]
  refine .issue (mark _ _ _ (payloadSite ip2092a1 (by decide) (by decide))
    (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Guard 2 ⟨0x2092a3,Vector.set r 0 ((r[3].setWidth 32).setWidth 64),
    inc.2.store v.flags,v.ram⟩ _
  rw [show r[3] = v.regs[3] by simp [r]]
  refine .issue (mark _ _ _ (payloadSite ip2092a3 (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  let f := (cmpSpec ((advance v.regs n)[12].setWidth 32) 0x5f5e100).store (inc.2.store v.flags)
  change Guard 1 ⟨0x2092aa,advance v.regs n,f,v.ram⟩ _
  have dest : 0x2092aa#64 + 6 + (0xffffff34#32).signExtend 64 = 0x2091e4 := by decide +kernel
  refine .issue (mark _ _ _ (payloadSite ip2092aa (by decide) (by decide)) (fun _ _ => rfl))
    rfl ?_ (fun _ => .nil) fun _ => .done ⟨?_,rfl,rfl⟩
  · intro _
    change (0x2092aa#64 + 6 + (0xffffff34#32).signExtend 64).toNat < 2^30
    rw [dest]
    decide
  · change (if condHolds 5 (StatusFlags.ofRFLAGS f) then
        0x2092aa#64 + 6 + (0xffffff34#32).signExtend 64 else 0x2092b0) = _
    have reg : (advance v.regs n)[12] = bump (n+1) := by simp [advance]
    simp only [dest,f,StatusFlags.ofRFLAGS_store,reg,neq_branch,Bool.not_eq_true',
      beq_eq_false_iff_ne,Ne,lastBudget before,ite_not]

theorem resetGuard (ip : v.pc = 0x2091e4) :
    Guard 1 v (Output 0x2091e9 (Vector.set v.regs 1 16) v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  exact .issue (mark _ _ _ (payloadSite ip2091e4 (by decide) (by decide)) (fun _ _ => rfl))
    rfl trivial (fun _ => .nil) fun _ => .done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.NicBar.LinkPoll
