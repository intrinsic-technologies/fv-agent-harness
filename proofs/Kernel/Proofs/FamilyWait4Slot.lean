import Kernel.Proofs.FamilyWait4Paths
import Kernel.Proofs.SlotModelForms
import Kernel.Proofs.FamilyVectorIOSlotSites
import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.LoaderBoundarySlot
import Kernel.Proofs.EgressRunSlot

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

slot_rule Form.cmpMem32Reg_ok
slot_rule Form.cmpRegMem32X_ok
slot_rule Form.not32_ok
slot_rule Form.test32X_ok
slot_rule Cert.wait4Stack
slot_rule Cert.wait4Call

namespace StackCopy
theorem Rules.wait4Stack {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : SlotModel.Site pc op) (ip : x.pc = pc) (g : op.guard x) (tame : Tame pc op)
    (stack : ∀ sample, InStack (op.eval x sample).write.journal)
    (cont : ∀ sample, SCert n ((op.eval x sample).apply x) Q) : SCert (n+1) x Q :=
  .issue site ip g stack tame cont

theorem Rules.wait4Call {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    (site : SlotModel.Site pc (SlotModel.Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside SlotModel.Workspace (x.sp-8) 8)
    (lo : 0x1220000 ≤ (x.sp-8).toNat) (hi : (x.sp-8).toNat + 8 ≤ 0x1240000)
    (cont : SCert n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    SCert (n+1) x Q :=
  Rules.callAt site dest ret hd hf low ip safe lo hi cont
end StackCopy
slot_rule FamilyWait4.ip201c50
slot_rule FamilyWait4.ip201c51
slot_rule FamilyWait4.ip201c54
slot_rule FamilyWait4.ip201c56
slot_rule FamilyWait4.ip201c58
slot_rule FamilyWait4.ip201c5a
slot_rule FamilyWait4.ip201c5c
slot_rule FamilyWait4.ip201c5d
slot_rule FamilyWait4.ip201c61
slot_rule FamilyWait4.ip201c65
slot_rule FamilyWait4.ip201c68
slot_rule FamilyWait4.ip201c6b
slot_rule FamilyWait4.ip201c6e
slot_rule FamilyWait4.ip201c73
slot_rule FamilyWait4.ip201c76
slot_rule FamilyWait4.ip201c79
slot_rule FamilyWait4.ip201c7d
slot_rule FamilyWait4.ip201c80
slot_rule FamilyWait4.ip201c84
slot_rule FamilyWait4.ip201c86
slot_rule FamilyWait4.ip201c88
slot_rule FamilyWait4.ip201c8b
slot_rule FamilyWait4.ip201c93
slot_rule FamilyWait4.ip201c95
slot_rule FamilyWait4.ip201c97
slot_rule FamilyWait4.ip201c99
slot_rule FamilyWait4.ip201c9c
slot_rule FamilyWait4.ip201c9e
slot_rule FamilyWait4.ip201ca4
slot_rule FamilyWait4.ip201ca7
slot_rule FamilyWait4.ip201ca9
slot_rule FamilyWait4.ip201cac
slot_rule FamilyWait4.ip201cae
slot_rule FamilyWait4.ip201cb1
slot_rule FamilyWait4.ip201cb4
slot_rule FamilyWait4.ip201cb9
slot_rule FamilyWait4.ip201cbd
slot_rule FamilyWait4.ip201cc0
slot_rule FamilyWait4.ip201cc3
slot_rule FamilyWait4.ip201cc7
slot_rule FamilyWait4.ip201ccc
slot_rule FamilyWait4.ip201cd2
slot_rule FamilyWait4.ip201cd6
slot_rule FamilyWait4.ip201cda
slot_rule FamilyWait4.ip201cdd
slot_rule FamilyWait4.ip201ce4
slot_rule FamilyWait4.ip201ce8
slot_rule FamilyWait4.ip201cea
slot_rule FamilyWait4.ip201ced
slot_rule FamilyWait4.ip201cf4
slot_rule FamilyWait4.ip201cfb
slot_rule FamilyWait4.ip201cfd
slot_rule FamilyWait4.ip201d00
slot_rule FamilyWait4.ip201d02
slot_rule FamilyWait4.ip201d04
slot_rule FamilyWait4.ip201d08
slot_rule FamilyWait4.ip201d0c
slot_rule FamilyWait4.ip201d10
slot_rule FamilyWait4.ip201d17
slot_rule FamilyWait4.ip201d1a
slot_rule FamilyWait4.ip201d1e
slot_rule FamilyWait4.ip201d24
slot_rule FamilyWait4.ip201d28
slot_rule FamilyWait4.ip201d2a
slot_rule FamilyWait4.ip201d2d
slot_rule FamilyWait4.ip201d2f
slot_rule FamilyWait4.ip201d33
slot_rule FamilyWait4.ip201d35
slot_rule FamilyWait4.ip201d38
slot_rule FamilyWait4.ip201d3c
slot_rule FamilyWait4.ip201d3e
slot_rule FamilyWait4.ip201d45
slot_rule FamilyWait4.ip201d48
slot_rule FamilyWait4.ip201d4c
slot_rule FamilyWait4.ip201d4d
slot_rule FamilyWait4.ip201d4f
slot_rule FamilyWait4.ip201d51
slot_rule FamilyWait4.ip201d53
slot_rule FamilyWait4.ip201d55
slot_rule FamilyWait4.ip201c82
slot_rule FamilyWait4.ip201d56

namespace FamilyWait4
theorem slot_workspace {k off n : Nat} (hk : k < 16) (h : off + n ≤ 912) :
    Inside Workspace (Direct.FamilyWait4.slot k + BitVec.ofNat 64 off) n := by
  have e := Direct.FamilyWait4.slot_toNat hk
  have sum : (Direct.FamilyWait4.slot k + BitVec.ofNat 64 off).toNat =
      0x20d4c0 + 912 * k + off := by
    rw [BitVec.toNat_add,e,BitVec.toNat_ofNat]
    omega
  unfold Inside
  rw [sum]
  refine ⟨by omega,by omega,fun p lo hi => .inl ⟨by omega,by omega⟩⟩

theorem stackWs {q : Addr} {m : Nat} (lo : 0x1220000 ≤ q.toNat) (hi : q.toNat + m ≤ 0x1240000) :
    Inside Workspace q m :=
  ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩
end FamilyWait4

slot_rule FamilyWait4.atPc
slot_rule FamilyWait4.prologue
slot_rule FamilyWait4.jccFall
slot_rule FamilyWait4.jccTake
slot_rule FamilyWait4.testState
slot_rule FamilyWait4.advance
slot_rule FamilyWait4.testParent
slot_rule FamilyWait4.testTarget
slot_rule FamilyWait4.testPid
slot_rule FamilyWait4.markFound
slot_rule FamilyWait4.epilogue
slot_rule FamilyWait4.releaseQuiet
slot_rule FamilyWait4.slotTail
slot_rule FamilyWait4.stateStep
slot_rule FamilyWait4.parentStep
slot_rule FamilyWait4.targetStep
slot_rule FamilyWait4.pidStep
slot_rule FamilyWait4.foundStep
slot_rule FamilyWait4.tailStep
slot_rule FamilyWait4.slotStep
slot_rule FamilyWait4.loop
slot_rule FamilyWait4.scan
slot_rule FamilyWait4.zombieQuiet
slot_rule FamilyWait4.copyCall
slot_rule FamilyWait4.afterCopy
slot_rule FamilyWait4.pidLoad
slot_rule FamilyWait4.procFree
slot_rule FamilyWait4.zombieEnd
slot_rule FamilyWait4.noZombie

stack_read FamilyWait4.prologue
stack_read FamilyWait4.scan
stack_read FamilyWait4.epilogue
stack_read FamilyWait4.zombieQuiet
stack_read FamilyWait4.copyCall
stack_read FamilyWait4.afterCopy
stack_read FamilyWait4.pidLoad
stack_read FamilyWait4.zombieEnd
stack_read FamilyWait4.noZombie

end Kernel.Proofs.Direct.SlotModel
