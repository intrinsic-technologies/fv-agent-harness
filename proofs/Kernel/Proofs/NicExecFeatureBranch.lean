import Kernel.Proofs.NicExecFeatureSites
import Kernel.Proofs.FlowCertGroupsReply
import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.EntryRestoreStringStart
import Kernel.Proofs.NicExecQueueBranch

namespace Kernel.Proofs.Direct.NicExec.Features
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicAdmin.Probe (Branch near)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {m : Ram}

theorem supported (reply : FlowCert.GroupsReply m)
    (copy : ∀ j, j < 64 → peek m (0x123fd60 + bump j) =
      peek m (bump (NicAdmin.slot 2) + bump j)) :
    memLoad m 0x123fd68 32 = 0xff := by
  apply BusMemory.ValueAt.ram _ (by decide)
  intro k hk
  have eq := copy (8+k) (by omega)
  have dst : (0x123fd60 : Addr) + bump (8+k) = 0x123fd68 + bump k := by
    unfold bump
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    rfl
  have src : bump (NicAdmin.slot 2) + bump (8+k) =
      bump (NicAdmin.slot 2 + 8 + k) := by
    unfold bump
    rw [← BitVec.ofNat_add,Nat.add_assoc]
  rw [dst,src] at eq
  exact eq.trans (reply.supported k hk)

theorem getTest (ip : x.pc = 0x209b08) :
    GuardCert 2 x (Branch (Queue.resultPC x 0x209c19 0x209b10) x) := by
  apply GuardCert.atPc ip
  refine .issue ip209b08 rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x209b0a,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine near ip209b0a 0x209c19 0x209b10 (by decide +kernel) (by decide)
    (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq,Queue.resultPC] <;> rfl

structure Selected (x y : View) : Prop where
  pc : y.pc = Queue.resultPC x 0x209c19 0x209b10
  zero : y.regs[14] = 0
  keep : KeepsRegs [14] x.regs y.regs
  ram : y.ram = x.ram

theorem getResult (ip : x.pc = 0x209b05) : GuardCert 3 x (Selected x) := by
  apply GuardCert.atPc ip
  guard_step ip209b05 with [Form.xor32X,Form.xor_bits]
  refine GuardCert.weaken (getTest rfl) ?_
  intro y h
  refine ⟨?_,?_,?_,h.ram⟩
  · rw [h.pc]
    simp [Queue.resultPC]
  · rw [h.regs]
    simp
  · intro j hj ne
    simp at ne
    rw [h.regs]
    simp [Ne.symm ne]

theorem setResult (ip : x.pc = 0x209b96) :
    GuardCert 2 x (Branch (Queue.resultPC x 0x209c19 0x209b9a) x) := by
  apply GuardCert.atPc ip
  refine .issue ip209b96 rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x209b98,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip209b98 0x209c19 0x209b9a (by decide) rfl (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq,Queue.resultPC] <;> rfl

theorem bitZero (ip : x.pc = 0x209b21) (cl : x.regs[1].setWidth 8 = 0xff) :
    GuardCert 2 x (Branch 0x209b2a x) := by
  apply GuardCert.atPc ip
  refine .issue ip209b21 rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x209b24,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[1].setWidth 8) 1).store x.flags,x.ram⟩ _
  refine near ip209b24 0x209c19 0x209b2a (by decide +kernel) (by decide)
    (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,cl] <;> rfl

theorem writeGroups (ip : x.pc = 0x209b1b) (ax : x.regs[0] = 31)
    (cl : x.regs[1].setWidth 8 = 0xff) :
    GuardCert 3 x (fun y => y.pc = 0x209b2a ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x62a9ec 31#32) := by
  have offset : (0x209b1b : Addr) + 6 + (0x420ecb#32).signExtend 64 = 0x62a9ec := by decide +kernel
  have next : (0x209b1b : Addr) + 6 = 0x209b21 := by decide
  have narrow : x.regs[0].setWidth 32 = 31 := congrArg (fun a : Addr => a.setWidth 32) ax
  refine .issue ip209b1b ip ?_ (fun _ => ?_) (fun _ => ?_)
  · change Inside Workspace (x.pc+6+(0x420ecb#32).signExtend 64) 4
    rw [ip,offset]
    direct_guard []
  · change SafeJournal (Write.store (x.pc+6+(0x420ecb#32).signExtend 64)
      (x.regs[0].setWidth 32)).journal
    rw [ip,offset]
    exact .store (by decide) (by decide)
  · change GuardCert 2 ⟨x.pc+6,x.regs,x.flags,
      memStore x.ram (x.pc+6+(0x420ecb#32).signExtend 64) (x.regs[0].setWidth 32)⟩ _
    rw [ip,offset,next,narrow]
    refine GuardCert.weaken (bitZero rfl cl) ?_
    intro y out
    exact ⟨out.pc,out.regs,out.ram⟩

structure Enabled (x y : View) : Prop where
  pc : y.pc = 0x209b2a
  ax : y.regs[0] = 31
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = memStore x.ram 0x62a9ec 31#32

theorem enable (ip : x.pc = 0x209b10) (bp : x.regs[5] = 0x123fe80)
    (mask : memLoad x.ram 0x123fd68 32 = 0xff) : GuardCert 6 x (Enabled x) := by
  apply GuardCert.atPc ip
  guard_step ip209b10 with [bp]
  · direct_guard []
  change GuardCert 5 ⟨0x209b16,x.put 1 ((memLoad x.ram 0x123fd68 32).setWidth 64),x.flags,x.ram⟩ _
  rw [mask]
  guard_step ip209b16 with [Form.move32]
  guard_step ip209b18 with [Form.imm83,Form.immGroup,Form.ImmMode.code,
    Form.ImmMode.width,Form.ImmMode.word,Form.ImmMode.rm,UserMap.and_value]
  refine GuardCert.weaken (writeGroups rfl (by simp) (by simp)) ?_
  rintro y ⟨pc,regs,ram⟩
  refine ⟨pc,?_,?_,ram⟩
  · rw [regs]
    simp
  · intro j hj keep
    simp at keep
    rw [regs]
    simp [Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.NicExec.Features

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.Features.getResult
boundary_direction NicExec.Features.setResult
boundary_direction NicExec.Features.enable

end Kernel.Proofs.Direct.LoaderBoundary.Direction
