import Kernel.Proofs.RoleLoaderSysArchBad
import Kernel.Proofs.ScheduleRunMsr

namespace Kernel.Proofs.Direct.SlotModel.SysArch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat entryAddr)
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem protectedFs (i : Fin 16) (v : Addr) :
    Avoids History.Protected (Write.store (fieldAddr i 736) v).journal := by
  have pos := field_nat i (off := 736) (by decide)
  have := i.isLt
  refine Direct.LoaderBoundary.Avoids.store
    (Direct.LoaderBoundary.LogCert.beforeMac (by rw [pos]; omega)) ?_ (by rw [pos]; omega)
  rw [pos]
  rintro p hp ((g | t) | files)
  · rcases g with cur | ⟨j,role⟩
    · unfold Window at hp cur
      omega
    · have := j.isLt
      unfold Window at hp role
      rcases Nat.lt_trichotomy j.val i.val with lt | eq | gt <;> omega
  · unfold BootPT.area at t
    unfold Window at hp
    omega
  · rcases files with ⟨u,fd⟩ | tables
    · have := u.isLt
      unfold Window at hp fd
      rcases Nat.lt_trichotomy u.val i.val with lt | eq | gt <;> omega
    · unfold Window at hp
      omega

theorem storeEntry (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (caller : rs[7] = entryAddr i) (ok : Direct.ProcessRun.ArchPrctlOk rs[6] rs[2]) :
    History.Safe.Proof 11 ⟨0x2013a0,rs,fl,m⟩ (Direct.ProcessRun.ArchStored rs m i) := by
  have code := ok.1
  have low := ok.2
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013a0 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013a7 rfl sameMx) with []
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip2013ae rfl sameMx)
    0x2013e9 0x2013b0 (by decide) (by decide) (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,code]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013b0 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013b3 rfl sameMx) with []
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip2013b7 rfl sameMx)
    0x2013e9 0x2013b9 (by decide) (by decide) (by decide) rfl ?_
  simp only [shrZero,low]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013b9 rfl sameMx) with []
  · rw [caller]
    exact SlotModel.ProcessRun.proc_write i (off := 736) (n := 8) (by decide)
  · rw [caller]
    exact protectedFs i _
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013c0 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013c5 rfl sameMx) with
    [Direct.UserMap.sub64,Direct.UserMap.sub_value,caller]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013c8 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013cc rfl sameMx) with
    [Direct.UserMap.imul32Imm32,Direct.UserMap.imul_value]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,Direct.ProcessRun.FsBound.write ok.low⟩
  · simpa using Direct.UserMap.proc_slot32 i
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]
  · rfl

theorem choiceEntry (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (caller : rs[7] = entryAddr i) (ok : Direct.ProcessRun.ArchPrctlOk rs[6] rs[2]) :
    History.Safe.Proof 13 ⟨0x2013a0,rs,fl,m⟩ (ProcessRun.ArchChoice rs m i) := by
  apply AvoidCert.bind (k := 2) (storeEntry rs fl m i caller ok)
  intro x h
  have old : memLoad x.ram 0x20d1f0#64 32 = memLoad m 0x20d1f0 32 := by
    rw [h.ram]
    apply read_past
    unfold Separate
    rw [field_nat i (by decide)]
    simp
    omega
  apply AvoidCert.atPc h.pc
  refine AvoidCert.issue (stamp _ _ SlotModel.ProcessRun.ip2013d2 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · exact Direct.UserMap.current_input
  · change History.Safe.Proof 1 ⟨0x2013d8,x.regs,(cmpSpec (memLoad x.ram 0x20d1f0#64 32)
        (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip2013d8 rfl sameMx)
      0x2013ea 0x2013da (by decide) rfl (by decide) rfl ?_
    apply AvoidCert.done
    refine ⟨?_,h.keep,h.ram,h.bound⟩
    have flip (b : Bool) : (if !b then 0x2013ea#64 else 0x2013da#64) =
        (if b then 0x2013da else 0x2013ea) := by cases b <;> rfl
    change (if condHolds 5 (StatusFlags.ofRFLAGS ((cmpSpec (memLoad x.ram 0x20d1f0#64 32)
      (x.regs[0].setWidth 32)).store x.flags)) then 0x2013ea else 0x2013da) = _
    rw [StatusFlags.ofRFLAGS_store,neq_branch,old,h.ax]
    exact flip _

theorem activeEntry (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (caller : rs[7] = entryAddr i) (ok : Direct.ProcessRun.ArchPrctlOk rs[6] rs[2])
    (sp : rs[4] = 0x123ff18) (active : Direct.UserMap.current m i = true) :
    History.Safe.Proof 17 ⟨0x2013a0,rs,fl,m⟩ (ProcessRun.ArchAtBase rs m i) := by
  apply AvoidCert.bind (k := 4) (choiceEntry rs fl m i caller ok)
  intro x h
  have stack := (h.keep 4 (by decide) (by decide)).trans sp
  have bp := h.keep 5 (by decide) (by decide)
  have dx := h.keep 2 (by decide) (by decide)
  have pc := h.pc
  rw [active] at pc
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013da rfl sameMx) with [stack,bp,h.ram]
  · slot_guard []
  · exact History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013db rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013de rfl sameMx) with [dx]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ip2013e1 rfl sameMx) 0x207520 0x2013e6
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,?_,rfl,word64_at _ _ _⟩
  · simpa using ok.low
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,Ne.symm keep.2.2.2.2]
    exact h.keep j hj (by simp [keep.1,keep.2.1,keep.2.2.2.2])

theorem fsArgs (x : View) (pc : x.pc = 0x207520) :
    History.Safe.Proof 4 x (Direct.Schedule.BaseArgs x 0x20752e false x.regs[7]) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.Schedule.ip207520 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.Schedule.ip207525 rfl sameMx) with
    [Direct.Schedule.baseValue]
  slot_avoid_step (stamp _ _ SlotModel.Schedule.ip207527 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.Schedule.ip20752a rfl sameMx) with
    [Direct.Schedule.baseValue]
  apply AvoidCert.done
  refine ⟨rfl,?_,Direct.Schedule.base_value_of_halves ?_ ?_,?_,rfl⟩
  · simp [Direct.Schedule.baseIndex]
  · simp
  · simp
  intro j hj free
  simp at free
  simp [Ne.symm free.1,Ne.symm free.2.1,Ne.symm free.2.2]

end Kernel.Proofs.Direct.SlotModel.SysArch
