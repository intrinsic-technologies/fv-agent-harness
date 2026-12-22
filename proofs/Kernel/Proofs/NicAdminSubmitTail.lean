import Kernel.Proofs.EntryRestoreNicSites
import Kernel.Proofs.LoaderBoundaryDirectionRule
import Kernel.Proofs.NicBarRxStores
import X86Proofs.Refine.Lemma.Store

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip209dfd : Site 0x209dfd (Form.load32 0 (.rip 0x420bdd)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209e03 : Site 0x209e03 (Form.inc32 0xc0) :=
  ⟨Form.inc32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209e05 : Site 0x209e05 (NicBar.store16 0 (.rip 0x420bd4)) :=
  ⟨NicBar.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209e0f : Site 0x209e0f (Form.imm32 0xb9 0xa800002c) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {x : View} {h : Nat} {m : Ram}

theorem incLow (tail : memLoad m 0x62a9e0 16 = BitVec.ofNat 16 h) :
    (((memLoad m 0x62a9e0 32 + 1#32).setWidth 64).setWidth 16) = BitVec.ofNat 16 (h+1) := by
  have eq := X86Proofs.Refine.extractLsb'_memLoad m 0x62a9e0 (n := 32) 0 16
    (by decide) (by decide) (by decide)
  change _ = memLoad m 0x62a9e0 16 at eq
  rw [← BitVec.setWidth_eq_extractLsb' (by decide)] at eq
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64),
    BitVec.setWidth_add _ _ (by decide),eq,tail,BitVec.ofNat_add]
  rfl

theorem addTail (pc : x.pc = 0x209dfd)
    (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h) :
    GuardCert 2 x (fun y => y.pc = 0x209e05 ∧ y.regs[0].setWidth 16 = BitVec.ofNat 16 (h+1) ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have addr : (0x209dfd : Addr) + 6 + (0x420bdd#32).signExtend 64 = 0x62a9e0 := by decide +kernel
  refine GuardCert.issue ip209dfd pc ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc + 6 + (0x420bdd#32).signExtend 64) 4
    rw [pc,addr]
    direct_guard []
  · change GuardCert 1 ⟨x.pc+6,x.put 0 ((memLoad x.ram
      (x.pc+6+(0x420bdd#32).signExtend 64) 32).setWidth 64),x.flags,x.ram⟩ _
    rw [pc,addr]
    guard_step ip209e03 with []
    refine .done ⟨rfl,?_,?_,rfl⟩
    · simpa using incLow tail
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep]

theorem saveTail (pc : x.pc = 0x209e05)
    (ax : x.regs[0].setWidth 16 = BitVec.ofNat 16 (h+1)) :
    GuardCert 1 x (fun y => y.pc = 0x209e0c ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x62a9e0 (BitVec.ofNat 16 (h+1))) := by
  have addr : (0x209e05 : Addr) + 7 + (0x420bd4#32).signExtend 64 = 0x62a9e0 := by decide +kernel
  refine GuardCert.issue ip209e05 pc ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+7+(0x420bd4#32).signExtend 64) 2
    rw [pc,addr]
    direct_guard []
  · change SafeJournal (Write.store (x.pc+7+(0x420bd4#32).signExtend 64)
      (x.regs[0].setWidth 16)).journal
    rw [pc,addr]
    exact SafeJournal.store (by decide) (by decide)
  · apply GuardCert.done
    refine ⟨?_,rfl,?_⟩
    · change x.pc+7 = 0x209e0c
      rw [pc]; rfl
    · change memStore x.ram (x.pc+7+(0x420bd4#32).signExtend 64)
        (x.regs[0].setWidth 16) = _
      rw [pc,addr,ax]

theorem tailRegs (pc : x.pc = 0x209e0c) (hh : h < 13)
    (ax : x.regs[0].setWidth 16 = BitVec.ofNat 16 (h+1)) :
    GuardCert 2 x (fun y => y.pc = 0x209e14 ∧ y.regs[0] = bump (h+1) ∧
      y.regs[1] = 0xa800002c ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  have value : (BitVec.ofNat 16 (h+1)).setWidth 64 = bump (h+1) :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  apply GuardCert.atPc pc
  guard_step EntryRestore.Nic.ip209e0c with [ProcRecovery.movzx16,ax]
  guard_step ip209e0f with []
  refine .done ⟨rfl,?_,by simp,?_,rfl⟩
  · simpa using value
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

structure Tail (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209e14
  value : y.regs[0] = bump (h+1)
  db : y.regs[1] = 0xa800002c
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = memStore x.ram 0x62a9e0 (BitVec.ofNat 16 (h+1))

theorem prepareBell (pc : x.pc = 0x209dfd) (hh : h < 13)
    (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h) :
    GuardCert 5 x (Tail h x) := by
  refine (addTail pc tail).bind (m := 3) ?_
  rintro y ⟨yp,ax,keep,ram⟩
  refine (saveTail yp ax).bind (m := 2) ?_
  rintro z ⟨zp,regs,mem⟩
  refine (tailRegs zp hh (by rw [regs,ax])).weaken ?_
  rintro u ⟨up,val,db,stay,last⟩
  rw [regs] at stay
  exact ⟨up,val,db,(keep.mono (by simp)).trans stay,by rw [last,mem,ram]⟩

end Kernel.Proofs.Direct.NicAdmin.Submit

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
boundary_direction NicAdmin.Submit.prepareBell
end Kernel.Proofs.Direct.LoaderBoundary.Direction
