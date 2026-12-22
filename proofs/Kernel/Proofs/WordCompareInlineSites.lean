import Kernel.Proofs.WordCompareSeek

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip202d2a : Site 0x202d2a (Form.jcc 4 0x10) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202d2c : Site 0x202d2c (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202d2f : Site 0x202d2f (Form.compare8 0x48 0xf8 0x20) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202d33 : Site 0x202d33 (Form.jcc 5 0xeb) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202d35 : Site 0x202d35 (Form.signed32 0x48 0xc0 0xffffffe8) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202d6a : Site 0x202d6a (Form.jcc 4 0xa) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202d6c : Site 0x202d6c (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202d6f : Site 0x202d6f (Form.cmp32 0xf9 0x20) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202d72 : Site 0x202d72 (Form.jcc 5 0xec) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202d74 : Site 0x202d74 (Form.jmp8 3) :=
  ⟨Form.jmp8_ok _,
    Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202d76 : Site 0x202d76 (Form.move 0x49 0xcc) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202f39 : Site 0x202f39 (Form.jcc 4 0x2a) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202f3b : Site 0x202f3b (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202f3e : Site 0x202f3e (Form.cmp32 0xf9 0x20) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202f41 : Site 0x202f41 (Form.jcc 5 0xed) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202f43 : Site 0x202f43 (Form.signed32 0x48 0xc0 0xffffffe8) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202f4a : Site 0x202f4a (Form.jmp8 0x1c) :=
  ⟨Form.jmp8_ok _,
    Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip202f65 : Site 0x202f65 (Form.move 0x48 0xc8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem probeSecond : Probe second := by
  intro x p i hi ip arg idx
  change x.regs[14] = procAddr p at arg
  change x.regs[1] = bump i at idx
  apply Cert.atPc ip
  refine .issue ip202d60 rfl ?_ fun _ => ?_
  · change Inside Inputs (slotAddr x.regs[14] x.regs[1]) 2
    rw [arg,idx]
    exact inTable p hi
  · change Cert 1 ⟨0x202d6a,x.regs,(cmpSpec (memLoad x.ram (slotAddr x.regs[14] x.regs[1]) 16)
      0).store x.flags,x.ram⟩ _
    rw [arg,idx]
    refine Cert.jcc ip202d6a 0x202d76 0x202d6c (by decide) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq,cell]
    rfl

theorem probeDup : Probe dup := by
  intro x p i hi ip arg idx
  change x.regs[7] = procAddr p at arg
  change x.regs[1] = bump i at idx
  apply Cert.atPc ip
  refine .issue ip202f30 rfl ?_ fun _ => ?_
  · change Inside Inputs (slotAddr x.regs[7] x.regs[1]) 2
    rw [arg,idx]
    exact inTable p hi
  · change Cert 1 ⟨0x202f39,x.regs,(cmpSpec (memLoad x.ram (slotAddr x.regs[7] x.regs[1]) 16)
      0).store x.flags,x.ram⟩ _
    rw [arg,idx]
    refine Cert.jcc ip202f39 0x202f65 0x202f3b (by decide) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq,cell]
    rfl

theorem nextSecond : Next second := by
  intro x i hi ip idx
  change x.regs[1] = bump i at idx
  apply Cert.atPc ip
  refine .issue ip202d6c rfl trivial fun _ => ?_
  refine .issue ip202d6f rfl trivial fun _ => ?_
  let v := Vector.set x.regs 1 (x.regs[1]+1)
  change Cert 1 ⟨0x202d72,v,(cmpSpec (v[1].setWidth 32) 32).store
    ((incSpec (StatusFlags.ofRFLAGS x.flags) x.regs[1]).2.store x.flags),x.ram⟩ _
  unfold v
  have up : bump i + 1 = bump (i+1) := bump_next i
  rw [Vector.getElem_set_self,idx,up]
  refine Cert.jcc ip202d72 0x202d60 0x202d74 (by decide +kernel) rfl (by decide) rfl ?_
  exact .done ⟨back32 hi _ _ _,rfl,rfl⟩

theorem nextDup : Next dup := by
  intro x i hi ip idx
  change x.regs[1] = bump i at idx
  apply Cert.atPc ip
  refine .issue ip202f3b rfl trivial fun _ => ?_
  refine .issue ip202f3e rfl trivial fun _ => ?_
  let v := Vector.set x.regs 1 (x.regs[1]+1)
  change Cert 1 ⟨0x202f41,v,(cmpSpec (v[1].setWidth 32) 32).store
    ((incSpec (StatusFlags.ofRFLAGS x.flags) x.regs[1]).2.store x.flags),x.ram⟩ _
  unfold v
  have up : bump i + 1 = bump (i+1) := bump_next i
  rw [Vector.getElem_set_self,idx,up]
  refine Cert.jcc ip202f41 0x202f30 0x202f43 (by decide +kernel) rfl (by decide) rfl ?_
  exact .done ⟨back32 hi _ _ _,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
