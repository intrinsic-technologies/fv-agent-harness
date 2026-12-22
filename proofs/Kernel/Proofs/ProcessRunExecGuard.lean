import Kernel.Proofs.ProcessRunDispatch
import Kernel.Proofs.SlotModelHistorySchedule
import Kernel.Proofs.ProcessRunExecDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

slot_history Safe.routeExecve
slot_history Safe.tail208464

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr}
  {x y u z : View} {m : Ram} {rs : Direct.ProcessRun.Regs}

structure ExecRoute (i : Fin 16) (x u : View) : Prop where
  target : u.pc = 0x201980
  path : u.regs[6] = x.regs[7]
  argv : u.regs[2] = x.regs[6]
  envp : u.regs[1] = x.regs[2]
  fresh : ∃ y, Fresh i x y ∧ KeepsRegs [0,1,2,6,8,9] y.regs u.regs ∧
    u.ram = SysTransition.pushed y

theorem exec_route (o : Origin s j i ip x) (nr : regRax (s j).cpu = 23) :
    SysTransition.History.Safe.Proof 183 x (ExecRoute i x) := by
  apply AvoidCert.bind (k := 21) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x208464 (number y) 10 :=
    num.symm ▸ SysTransition.History.Safe.routeExecve
  apply AvoidCert.bind (k := 2) (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (SysTransition.History.Safe.tail208464 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  obtain ⟨_,first,second,third,_⟩ := f.arguments
  refine ⟨pc,?_,?_,?_,y,f,regs ▸ h.toArgs.restored,mem.trans h.mem⟩
  · rw [regs]
    exact (popped_keep z 6 (by decide) (by decide)).trans (h.first.trans first)
  · rw [regs]
    exact (popped_keep z 2 (by decide) (by decide)).trans (h.second.trans second)
  · rw [regs]
    exact (popped_keep z 1 (by decide) (by decide)).trans (h.third.trans third)

omit [Kernel.Proofs.NetworkConfig] in
theorem exec_enter (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) :
    SysTransition.History.Safe.Proof 8 ⟨0x201980,rs,fl,m⟩
      (fun y => y.pc = 0x201991 ∧ ExecSetup rs m y) := by
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201980 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201981 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201984 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201986 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201988 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip20198a rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip20198c rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip20198d rfl sameMx) with
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem exec_compare (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) :
    SysTransition.History.Safe.Proof 2 ⟨0x201991,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x201ac7 0x20199e) := by
  refine AvoidCert.issue (stamp _ _ SlotModel.ProcessRun.ip201991 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact proc_input i (off := 708) (n := 4) (by decide)
  · change SysTransition.History.Safe.Proof 1
      ⟨0x201998,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip201998 rfl sameMx)
      0x201ac7 0x20199e (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

theorem exec_branch (h : ExecRoute i x u) (o : Origin s j i ip x) :
    SysTransition.History.Safe.Proof 10 u (fun z =>
      z.pc = (if field (s j) i lm.procFsCapOff = 0 then 0x201ac7 else 0x20199e) ∧
      ExecSetup u.regs u.ram z) := by
  obtain ⟨target,_,_,_,y,f,keep,mem⟩ := h
  have sp := (keep 4 (by decide) (by decide)).trans f.spAt
  have arg := (keep 7 (by decide) (by decide)).trans f.proc
  apply AvoidCert.atPc target
  apply AvoidCert.bind (k := 2) (exec_enter _ _ _ sp)
  rintro z ⟨pc,setup⟩
  have role : Frame RoleBytes (s j).cpu.external z.ram := by
    rw [setup.ram,mem]
    exact ((o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp).trans
      (execStack_roles _ _)
  have eq : memLoad z.ram (fieldAddr i 708) 32 = (field (s j) i lm.procFsCapOff).toBitVec :=
    (role.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      (field_load (s j) i (off := 708) (by decide))
  have zero : memLoad z.ram (fieldAddr i 708) 32 = 0 ↔ field (s j) i lm.procFsCapOff = 0 :=
    ⟨fun a => UInt32.toBitVec_inj.mp (eq.symm.trans a),
      fun a => eq.trans (congrArg UInt32.toBitVec a)⟩
  apply AvoidCert.atPc pc
  apply AvoidCert.weaken (exec_compare _ _ _ i ((setup.keep 7 (by decide) (by decide)).trans arg))
  rintro _ rfl
  exact ⟨by simp only [tested,zero],setup.sp,setup.bp,setup.keep,setup.ram⟩

structure ExecRefused (rs : Direct.ProcessRun.Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = 0xfffffffffffffff3
  bx : z.regs[3] = rs[3]
  stride : z.regs[15] = rs[15]
  mem : z.ram = execStack rs m

omit [Kernel.Proofs.NetworkConfig] in
theorem exec_refused (pc : z.pc = 0x201ac7) (h : ExecSetup rs m z)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    SysTransition.History.Safe.Proof 10 z (ExecRefused rs m) := by
  have word : memLoad z.ram 0x123ff18 64 = 0x200cae := by
    rw [h.ram]
    direct_readback [execStack]
    exact ret
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ac7 rfl sameMx) with [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ace rfl sameMx) with [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ad1 rfl sameMx) with [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ad5 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ad6 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ad8 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ada rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201adc rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201ade rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip201adf rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,?_,h.ram⟩
  · direct_readback [h.ram,execStack]
  · direct_readback [h.ram,execStack]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
