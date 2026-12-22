import Kernel.Proofs.PrepQuietReadSelect

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {j : Fin 128}

def count (x : View) : Nat := min x.regs[1].toNat 4096

def tag (m : Ram) (j : Fin 128) := memLoad m (openFileAddr lm j.val + 4) 32

theorem record_area (j : Fin 128) : Inside Workspace (openFileAddr lm j.val) 24 := by
  unfold Inside
  rw [Direct.FsRecovery.reference_nat j.isLt]
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem cmov_min (a b : Addr) :
    (if condHolds 2 (cmpSpec a b) then a else b) = bump (min a.toNat b.toNat) := by
  rw [Direct.PrepParams.cmp_jb]
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h,ite_eq_left rfl,Nat.min_eq_left (Nat.le_of_lt h)]
    rw [bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [decide_eq_false h,ite_eq_right (by decide),Nat.min_eq_right (Nat.le_of_not_gt h)]
    rw [bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem clamp (pc : x.pc = 0x202579) :
    Cert 3 x (fun y => y.pc = 0x202589 ∧ y.regs[3] = bump (count x) ∧
      KeepsRegs [3] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202579 with []
  slot_step ip202580 with []
  slot_step ip202585 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · rw [Vector.getElem_set_self]
    exact cmov_min x.regs[1] 4096
  · intro k hk free
    have ne : 3 ≠ k := fun h => free (by simp [h])
    simp [ne]

theorem load_kind (pc : x.pc = 0x202589) (ptr : x.regs[12] = openFileAddr lm j.val) :
    Cert 1 x (fun y => y.pc = 0x20258e ∧ y.regs[0].setWidth 32 = tag x.ram j ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have area := ((record_area j).sub 4 4 (by decide)).mono fun _ => Workspace.input
  apply Cert.atPc pc
  slot_step ip202589 with [Direct.RandomRun.load32X,ptr]
  · exact area
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [tag]
  · intro k hk free
    have ne : 0 ≠ k := fun h => free (by simp [h])
    simp [ne]

theorem test_file (pc : x.pc = 0x20258e) :
    Cert 2 x (fun y => y.pc = (if x.regs[0].setWidth 32 = 1 then 0x202672 else 0x202597) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine .issue ip20258e rfl trivial fun _ => ?_
  change Cert 1 ⟨0x202591,x.regs,(cmpSpec (x.regs[0].setWidth 32) 1).store x.flags,x.ram⟩ _
  refine Cert.jcc32 ip202591 0x202672 0x202597 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]

theorem test_dir (pc : x.pc = 0x202597) :
    Cert 2 x (fun y => y.pc = (if x.regs[0].setWidth 32 = 2 then 0x202669 else 0x2025a0) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine .issue ip202597 rfl trivial fun _ => ?_
  change Cert 1 ⟨0x20259a,x.regs,(cmpSpec (x.regs[0].setWidth 32) 2).store x.flags,x.ram⟩ _
  refine Cert.jcc32 ip20259a 0x202669 0x2025a0 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]

theorem test_pipe (pc : x.pc = 0x2025a0) :
    Cert 2 x (fun y => y.pc = (if x.regs[0].setWidth 32 = 3 then 0x2025a9 else 0x20267f) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine .issue ip2025a0 rfl trivial fun _ => ?_
  change Cert 1 ⟨0x2025a3,x.regs,(cmpSpec (x.regs[0].setWidth 32) 3).store x.flags,x.ram⟩ _
  refine Cert.jcc32 ip2025a3 0x20267f 0x2025a9 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  by_cases h : x.regs[0].setWidth 32 = 3 <;> simp [h]

def destination (k : BitVec 32) : Addr :=
  if k = 1 then 0x202672 else if k = 2 then 0x202669 else if k = 3 then 0x2025a9 else 0x20267f

def checks (k : BitVec 32) : Nat := if k = 1 then 2 else if k = 2 then 4 else 6

theorem classify (pc : x.pc = 0x20258e) (k : BitVec 32) (ax : x.regs[0].setWidth 32 = k) :
    Cert (checks k) x (fun y => y.pc = destination k ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  unfold checks destination
  by_cases file : k = 1
  · rw [ite_eq_left file,ite_eq_left file]
    refine (test_file pc).weaken ?_
    rintro y ⟨ip,r,m⟩
    exact ⟨by rwa [ax,ite_eq_left file] at ip,r,m⟩
  rw [ite_eq_right file,ite_eq_right file]
  by_cases dir : k = 2
  · rw [ite_eq_left dir,ite_eq_left dir]
    refine Cert.bind (m := 2) (test_file pc) ?_
    rintro y ⟨ip,r,m⟩
    rw [ax,ite_eq_right file] at ip
    refine (test_dir ip).weaken ?_
    rintro z ⟨zp,zr,zm⟩
    rw [r,ax,ite_eq_left dir] at zp
    exact ⟨zp,zr.trans r,zm.trans m⟩
  rw [ite_eq_right dir,ite_eq_right dir]
  refine Cert.bind (m := 4) (test_file pc) ?_
  rintro y ⟨ip,r,m⟩
  rw [ax,ite_eq_right file] at ip
  refine Cert.bind (m := 2) (test_dir ip) ?_
  rintro z ⟨zp,zr,zm⟩
  rw [r,ax,ite_eq_right dir] at zp
  refine (test_pipe zp).weaken ?_
  rintro t ⟨tp,tr,tm⟩
  rw [zr,r,ax] at tp
  exact ⟨tp,tr.trans (zr.trans r),tm.trans (zm.trans m)⟩

end Kernel.Proofs.Direct.SlotModel.SysRead
