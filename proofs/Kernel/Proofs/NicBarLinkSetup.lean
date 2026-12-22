import Kernel.Proofs.NicBarLinkSites
import Kernel.Proofs.EntryRestoreStringStart
import Kernel.Proofs.LoaderBoundaryDirectionReport
import Kernel.Proofs.NicBarPayloadGuard

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open LoaderBoundary.Direction (Guard mark)
open EntryRestore.Nic.Link (Output slot)
open NicExec (SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def resultRam (m : Ram) := memStore m 0x62a9dc 4#32
def readGroups (v : View) :=
  Vector.set v.regs 13 ((memLoad (resultRam v.ram) 0x62a9ec 32).setWidth 64)
def firstRegs (v : View) := Vector.set (readGroups v) 12 0
def setupRam (v : View) := memStore (memStore v.ram 0x123ff58 v.regs[0]) 0x123ffa4 0#32
def clearRegs (r : Regs) := Vector.set (Vector.set r 0 0) 3 0
def scanRegs (r : Regs) := Vector.set (clearRegs r) 1 16

variable {v : View} {a : Addr} {f : Addr} {r : Regs} {m : Ram}

private theorem clearBudget :
    Guard 1 ⟨0x2091cd,r,f,m⟩ (Output 0x2091d0 (Vector.set r 12 0) m) := by
  refine .issue (mark _ _ _ (payloadSite ip2091cd (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial
    (fun _ => .nil) fun q => .done ⟨rfl,?_,rfl⟩
  let b := r[12].setWidth 32
  change Vector.set r 12 ((xorSpec (oracleBit q.oracle) b b).1.setWidth 64) = _
  rw [Form.xor_self]
  rfl

private theorem readGuard :
    Guard 2 ⟨0x2091c6,r,f,m⟩ (Output 0x2091d0
      (Vector.set (Vector.set r 13 ((memLoad m 0x62a9ec 32).setWidth 64)) 12 0) m) := by
  have addr : 0x2091c6#64 + 7 + (0x42181f#32).signExtend 64 = 0x62a9ec := by decide +kernel
  refine .issue (mark _ _ _ (payloadSite ip2091c6 (by decide) (by decide)) (fun _ _ => rfl))
    rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (0x2091c6#64 + 7 + (0x42181f#32).signExtend 64) 4
    rw [addr]
    direct_guard []
  · change Guard 1 ⟨0x2091cd,Vector.set r 13
      ((memLoad m (0x2091c6#64 + 7 + (0x42181f#32).signExtend 64) 32).setWidth 64),f,m⟩ _
    rw [addr]
    exact clearBudget

theorem beginGuard (ip : v.pc = 0x2091bc) :
    Guard 3 v (Output 0x2091d0 (firstRegs v) (resultRam v.ram)) := by
  refine LoaderBoundary.Direction.Checked.NicExec.GuardCert.storeResult
    (mark _ _ _ (payloadSite ip2091bc (by decide) (by decide)) (fun _ _ => rfl))
    (next := 0x2091c6) (by decide +kernel) rfl ip ?_
  exact readGuard (m := resultRam v.ram) (r := v.regs) (f := v.flags)

private theorem clearTail (bp : r[5] = 0x123ffd0) :
    Guard 3 ⟨0x2091db,r,f,m⟩ (Output 0x2091e9 (Vector.set (Vector.set r 3 0) 1 16)
      (memStore m 0x123ffa4 0#32)) := by
  have ea : slot r = 0x123ffa4 := by rw [slot,bp]; decide
  refine .issue (mark _ _ _ (payloadSite ip2091db (by decide) (by decide)) (fun _ _ => rfl))
    rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (slot r) 4
    rw [ea]
    direct_guard []
  · change SafeJournal (Write.store (slot r) 0#32).journal
    rw [ea]
    exact .store (by decide) (by decide)
  · change Guard 2 ⟨0x2091e2,r,f,memStore m (slot r) 0#32⟩ _
    rw [ea]
    refine .issue (mark _ _ _ (payloadSite ip2091e2 (by decide) (by decide))
      (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun q => ?_
    let b := r[3].setWidth 32
    let z := xorSpec (oracleBit q.oracle) b b
    change Guard 1 ⟨0x2091e4,Vector.set r 3 (z.1.setWidth 64),z.2.store f,
      memStore m 0x123ffa4 0#32⟩ _
    rw [show z.1.setWidth 64 = 0 by unfold z; rw [Form.xor_self]; rfl]
    exact .issue (mark _ _ _ (payloadSite ip2091e4 (by decide) (by decide)) (fun _ _ => rfl))
      rfl trivial (fun _ => .nil) fun _ => .done ⟨rfl,rfl,rfl⟩

theorem setupGuard (ip : v.pc = 0x2091d5) (bp : v.regs[5] = 0x123ffd0) :
    Guard 5 v (Output 0x2091e9 (scanRegs v.regs) (setupRam v)) := by
  have ea : v.regs[5] + (0x88#8).signExtend 64 = 0x123ff58 := by rw [bp]; decide
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite ip2091d5 (by decide) (by decide)) (fun _ _ => rfl))
    rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (v.regs[5] + (0x88#8).signExtend 64) 8
    rw [ea]
    direct_guard []
  · change SafeJournal (Write.store (v.regs[5] + (0x88#8).signExtend 64) v.regs[0]).journal
    rw [ea]
    exact .store (by decide) (by decide)
  · change Guard 4 ⟨0x2091d9,v.regs,v.flags,
      memStore v.ram (v.regs[5]+(0x88#8).signExtend 64) v.regs[0]⟩ _
    rw [ea]
    refine .issue (mark _ _ _ (payloadSite ip2091d9 (by decide) (by decide))
      (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun q => ?_
    let b := v.regs[0].setWidth 32
    let z := xorSpec (oracleBit q.oracle) b b
    change Guard 3 ⟨0x2091db,Vector.set v.regs 0 (z.1.setWidth 64),z.2.store v.flags,
      memStore v.ram 0x123ff58 v.regs[0]⟩ _
    rw [show z.1.setWidth 64 = 0 by unfold z; rw [Form.xor_self]; rfl]
    exact clearTail (r := Vector.set v.regs 0 0) (by simp [bp])

end Kernel.Proofs.Direct.NicBar.LinkPoll
