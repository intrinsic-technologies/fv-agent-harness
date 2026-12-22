import Kernel.Proofs.EntryRestoreNicRules
import Kernel.Proofs.SlotModel
import Kernel.Proofs.KernelTables.RuntimeFdTables

namespace Kernel.Proofs.Direct.WordCompare
open X86Proofs EntryRestore.Nic
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem ip20254a : Site 0x20254a (cmp16ImmX 0x41 0xf8 0x80) :=
  ⟨cmp16ImmX_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202743 : Site 0x202743 (cmp16ImmX 0x41 0xf8 0x80) :=
  ⟨cmp16ImmX_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20254f : Site 0x20254f (Form.jcc 3 0xc) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202748 : Site 0x202748 (Form.jcc 3 0xc) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {x : View}

def Checked (x : View) (n : BitVec 16) (yes no : Addr) (y : View) : Prop :=
  y.pc = (if 0 < n.toNat ∧ n.toNat ≤ 128 then yes else no) ∧ y.regs = x.regs ∧ y.ram = x.ram

theorem checkR8 {pc : Addr} (cmp : Site pc (cmp16ImmX 0x41 0xf8 0x80))
    (jae : Site (pc+5) (Form.jcc 3 0xc)) (ip : x.pc = pc) (n : BitVec 16)
    (index : x.regs[8].setWidth 16 = ((n.setWidth 64 - 129).setWidth 32).setWidth 16)
    (yes no : Addr) (taken : pc+5+2+(0xc#8).signExtend 64 = yes)
    (next : pc+5+2 = no) (low : yes.toNat < 2^30) :
    Cert 2 x (Checked x n yes no) := by
  apply Cert.atPc ip
  refine .issue cmp rfl trivial fun _ => ?_
  change Cert 1 ⟨pc+5,x.regs,(cmpSpec (x.regs[8].setWidth 16) 0xff80).store x.flags,x.ram⟩ _
  rw [index]
  refine Cert.jcc jae yes no taken next low rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,condHolds_3,Bool.not_eq_true']
  have below := Kernel.Proofs.KernelObjects.FdPipe.lookup_guard n
  by_cases ok : 0 < n.toNat ∧ n.toNat ≤ 128
  · rw [ite_eq_left ok,ite_eq_left (Bool.eq_false_iff.mpr (fun h => below.mp h ok))]
  · rw [ite_eq_right ok,below.mpr ok,ite_eq_right (by decide)]

theorem read20254a (ip : x.pc = 0x20254a) (n : BitVec 16)
    (index : x.regs[8].setWidth 16 = ((n.setWidth 64 - 129).setWidth 32).setWidth 16) :
    Cert 2 x (Checked x n 0x20255d 0x202551) :=
  checkR8 ip20254a ip20254f ip n index _ _ (by decide) rfl (by decide)

theorem write202743 (ip : x.pc = 0x202743) (n : BitVec 16)
    (index : x.regs[8].setWidth 16 = ((n.setWidth 64 - 129).setWidth 32).setWidth 16) :
    Cert 2 x (Checked x n 0x202756 0x20274a) :=
  checkR8 ip202743 ip202748 ip n index _ _ (by decide) rfl (by decide)

end Kernel.Proofs.Direct.WordCompare

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
slot_rule EntryRestore.Nic.cmp16ImmX_ok
slot_rule WordCompare.ip20254a
slot_rule WordCompare.ip202743
slot_rule WordCompare.ip20254f
slot_rule WordCompare.ip202748
slot_rule WordCompare.checkR8
slot_rule WordCompare.read20254a
slot_rule WordCompare.write202743

end Kernel.Proofs.Direct.SlotModel
