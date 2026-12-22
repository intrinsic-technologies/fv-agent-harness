import Harness.Proofs.ResultErrorPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

variable {s t origin : CPU}

def Epilogue (s : CPU) : Prop :=
  DataReadable s (stackPtr s) 8 → Loaded s.external →
    ∃ t, ToolsTrace.Restored s t 5 (stackTop s) ∧ ProcessTools.OffGate t ∧
      (DataReadable t (stackPtr t) 8 → (stackTop t).toNat < memoryLimit Mem →
        ∃ u, ToolsTrace.Retired t u)

def Selected (s : CPU) (name : String) : Prop :=
  ∃ t, Safe s t ∧ t.external = s.external ∧ Keep s t [0] ∧
    Message (gpr t 0) (literal name) ∧ ProcessTools.OffGate t ∧ Epilogue t

theorem load15e8 (h : ToolsTrace.Cursor nameCode origin s 0x15e8) (same : gpr s = gpr origin) :
    Selected origin "ECHILD" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x15ef
    (lea_r64_effect_step 0x1000015e8 0x48 (by decide) 0 (.rip 0x1ab8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000015e8 0x48 (by decide) 0 (.rip 0x1ab8) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x1000030a7 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameECHILD
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x15f0 5 1
      (pop_r64_effect_step_data 0x1000015ef 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x1000015ef 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x15f0 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load161f (h : ToolsTrace.Cursor nameCode origin s 0x161f) (same : gpr s = gpr origin) :
    Selected origin "EEXIST" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1626
    (lea_r64_effect_step 0x10000161f 0x48 (by decide) 0 (.rip 0x1cc7) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000161f 0x48 (by decide) 0 (.rip 0x1cc7) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x1000032ed := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEEXIST
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1627 5 1
      (pop_r64_effect_step_data 0x100001626 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001626 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1627 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load1650 (h : ToolsTrace.Cursor nameCode origin s 0x1650) (same : gpr s = gpr origin) :
    Selected origin "ENOENT" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1657
    (lea_r64_effect_step 0x100001650 0x48 (by decide) 0 (.rip 0x19d6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001650 0x48 (by decide) 0 (.rip 0x19d6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x10000302d := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameENOENT
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1658 5 1
      (pop_r64_effect_step_data 0x100001657 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001657 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1658 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load166f (h : ToolsTrace.Cursor nameCode origin s 0x166f) (same : gpr s = gpr origin) :
    Selected origin "ENOSYS" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1676
    (lea_r64_effect_step 0x10000166f 0x48 (by decide) 0 (.rip 0x1a65) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000166f 0x48 (by decide) 0 (.rip 0x1a65) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x1000030db := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameENOSYS
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1677 5 1
      (pop_r64_effect_step_data 0x100001676 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001676 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1677 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load1688 (h : ToolsTrace.Cursor nameCode origin s 0x1688) (same : gpr s = gpr origin) :
    Selected origin "ENOSPC" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x168f
    (lea_r64_effect_step 0x100001688 0x48 (by decide) 0 (.rip 0x19a5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001688 0x48 (by decide) 0 (.rip 0x19a5) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x100003034 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameENOSPC
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1690 5 1
      (pop_r64_effect_step_data 0x10000168f 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x10000168f 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1690 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load16a1 (h : ToolsTrace.Cursor nameCode origin s 0x16a1) (same : gpr s = gpr origin) :
    Selected origin "EINVAL" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x16a8
    (lea_r64_effect_step 0x1000016a1 0x48 (by decide) 0 (.rip 0x1b83) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000016a1 0x48 (by decide) 0 (.rip 0x1b83) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x10000322b := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEINVAL
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x16a9 5 1
      (pop_r64_effect_step_data 0x1000016a8 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x1000016a8 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x16a9 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load16ba (h : ToolsTrace.Cursor nameCode origin s 0x16ba) (same : gpr s = gpr origin) :
    Selected origin "EACCES" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x16c1
    (lea_r64_effect_step 0x1000016ba 0x48 (by decide) 0 (.rip 0x1c0e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000016ba 0x48 (by decide) 0 (.rip 0x1c0e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x1000032cf := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEACCES
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x16c2 5 1
      (pop_r64_effect_step_data 0x1000016c1 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x1000016c1 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x16c2 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load16cf (h : ToolsTrace.Cursor nameCode origin s 0x16cf) (same : gpr s = gpr origin) :
    Selected origin "ENOEXEC" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x16d6
    (lea_r64_effect_step 0x1000016cf 0x48 (by decide) 0 (.rip 0x1b65) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000016cf 0x48 (by decide) 0 (.rip 0x1b65) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x10000323b := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameENOEXEC
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x16d7 5 1
      (pop_r64_effect_step_data 0x1000016d6 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x1000016d6 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x16d7 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load16d8 (h : ToolsTrace.Cursor nameCode origin s 0x16d8) (same : gpr s = gpr origin) :
    Selected origin "ENOTEMPTY" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x16df
    (lea_r64_effect_step 0x1000016d8 0x48 (by decide) 0 (.rip 0x1ab1) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000016d8 0x48 (by decide) 0 (.rip 0x1ab1) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x100003190 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameENOTEMPTY
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x16e0 5 1
      (pop_r64_effect_step_data 0x1000016df 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x1000016df 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x16e0 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load16e1 (h : ToolsTrace.Cursor nameCode origin s 0x16e1) (same : gpr s = gpr origin) :
    Selected origin "EPIPE" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x16e8
    (lea_r64_effect_step 0x1000016e1 0x48 (by decide) 0 (.rip 0x197f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000016e1 0x48 (by decide) 0 (.rip 0x197f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x100003067 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEPIPE
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x16e9 5 1
      (pop_r64_effect_step_data 0x1000016e8 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x1000016e8 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x16e9 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load16ea (h : ToolsTrace.Cursor nameCode origin s 0x16ea) (same : gpr s = gpr origin) :
    Selected origin "ENOTDIR" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x16f1
    (lea_r64_effect_step 0x1000016ea 0x48 (by decide) 0 (.rip 0x1967) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000016ea 0x48 (by decide) 0 (.rip 0x1967) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x100003058 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameENOTDIR
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x16f2 5 1
      (pop_r64_effect_step_data 0x1000016f1 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x1000016f1 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x16f2 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load16f3 (h : ToolsTrace.Cursor nameCode origin s 0x16f3) (same : gpr s = gpr origin) :
    Selected origin "EISDIR" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x16fa
    (lea_r64_effect_step 0x1000016f3 0x48 (by decide) 0 (.rip 0x19da) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000016f3 0x48 (by decide) 0 (.rip 0x19da) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x1000030d4 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEISDIR
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x16fb 5 1
      (pop_r64_effect_step_data 0x1000016fa 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x1000016fa 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x16fb := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load16fc (h : ToolsTrace.Cursor nameCode origin s 0x16fc) (same : gpr s = gpr origin) :
    Selected origin "EAGAIN" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1703
    (lea_r64_effect_step 0x1000016fc 0x48 (by decide) 0 (.rip 0x1bc5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000016fc 0x48 (by decide) 0 (.rip 0x1bc5) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x1000032c8 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEAGAIN
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1704 5 1
      (pop_r64_effect_step_data 0x100001703 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001703 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1704 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load1705 (h : ToolsTrace.Cursor nameCode origin s 0x1705) (same : gpr s = gpr origin) :
    Selected origin "EPERM" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x170c
    (lea_r64_effect_step 0x100001705 0x48 (by decide) 0 (.rip 0x191b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001705 0x48 (by decide) 0 (.rip 0x191b) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x100003027 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEPERM
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x170d 5 1
      (pop_r64_effect_step_data 0x10000170c 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x10000170c 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x170d := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load170e (h : ToolsTrace.Cursor nameCode origin s 0x170e) (same : gpr s = gpr origin) :
    Selected origin "EMFILE" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1715
    (lea_r64_effect_step 0x10000170e 0x48 (by decide) 0 (.rip 0x194b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000170e 0x48 (by decide) 0 (.rip 0x194b) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x100003060 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEMFILE
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1716 5 1
      (pop_r64_effect_step_data 0x100001715 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001715 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1716 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load1717 (h : ToolsTrace.Cursor nameCode origin s 0x1717) (same : gpr s = gpr origin) :
    Selected origin "ENOMEM" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x171e
    (lea_r64_effect_step 0x100001717 0x48 (by decide) 0 (.rip 0x1add) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001717 0x48 (by decide) 0 (.rip 0x1add) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x1000031fb := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameENOMEM
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x171f 5 1
      (pop_r64_effect_step_data 0x10000171e 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x10000171e 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x171f := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load1720 (h : ToolsTrace.Cursor nameCode origin s 0x1720) (same : gpr s = gpr origin) :
    Selected origin "EIO" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1727
    (lea_r64_effect_step 0x100001720 0x48 (by decide) 0 (.rip 0x1987) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001720 0x48 (by decide) 0 (.rip 0x1987) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x1000030ae := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEIO
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1728 5 1
      (pop_r64_effect_step_data 0x100001727 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001727 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1728 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load1729 (h : ToolsTrace.Cursor nameCode origin s 0x1729) (same : gpr s = gpr origin) :
    Selected origin "EFAULT" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1730
    (lea_r64_effect_step 0x100001729 0x48 (by decide) 0 (.rip 0x18d6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001729 0x48 (by decide) 0 (.rip 0x18d6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x100003006 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEFAULT
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1731 5 1
      (pop_r64_effect_step_data 0x100001730 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001730 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1731 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load1732 (h : ToolsTrace.Cursor nameCode origin s 0x1732) (same : gpr s = gpr origin) :
    Selected origin "EBADF" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1739
    (lea_r64_effect_step 0x100001732 0x48 (by decide) 0 (.rip 0x19cc) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001732 0x48 (by decide) 0 (.rip 0x19cc) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x100003105 := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEBADF
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x173a 5 1
      (pop_r64_effect_step_data 0x100001739 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001739 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x173a := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

theorem load173b (h : ToolsTrace.Cursor nameCode origin s 0x173b) (same : gpr s = gpr origin) :
    Selected origin "E?" := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1742
    (lea_r64_effect_step 0x10000173b 0x48 (by decide) 0 (.rip 0x19c9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000173b 0x48 (by decide) 0 (.rip 0x19c9) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr s) 0 0x10000310b := written (t := t) (s := s) (d := 0)
    e.writes (fun x ne => e.agrees.agree (.reg x)
      (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  refine ⟨t,namePath pt.route,pt.mem,?_,?_,offAt pt.rip,?_⟩
  · intro x ne
    rw [regs,same,setReg,ite_eq_right (show x ≠ 0 by simpa using ne)]
  · rw [regs]
    exact Message.nameEOther
  · intro read live
    obtain ⟨u,ready,ip,pop⟩ := ToolsTrace.popReg pt.toSite read 0x1743 5 1
      (pop_r64_effect_step_data 0x100001742 0x5d (by decide) (by decide))
      (pop_r64_effect_exact_data 0x100001742 0x5d (by decide)) rfl rfl rfl
    have image : Loaded u.external := pop.mem.symm ▸ live
    have site : Binary.Site nameCode u 0x1743 := ⟨ready,ip,wide,image.code nameCodeFound⟩
    exact ⟨u,pop,offAt ip,fun src low => ToolsTrace.ret site src low rfl rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults.Err
