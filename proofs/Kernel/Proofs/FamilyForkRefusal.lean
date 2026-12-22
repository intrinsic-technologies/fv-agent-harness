import Kernel.Proofs.ProcessRunExecGuard
import Kernel.Proofs.ProcessRunForkDispatch
import Kernel.Proofs.ProcessRunForkStack
import Kernel.Proofs.DwordCompareForkSlot
import Kernel.Proofs.SlotModelHistoryGetpid
import Kernel.Proofs.ProcessRunForkBirth

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh Answer Rejected)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j : Nat} {s : TraceStates} {p : Fin 16} {ip : Addr} {x y u z : View}

theorem forkCompareSafe (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (p : Fin 16)
    (proc : rs[7] = entryAddr p) :
    SysTransition.History.Safe.Proof 2 ⟨0x2013f0,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr p 712) 32) 0x2015d4 0x2013fd) := by
  refine AvoidCert.issue (stamp _ _ SlotModel.ProcessRun.ip2013f0 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 712) 4
    rw [proc]
    exact proc_input p (off := 712) (n := 4) (by decide)
  · change SysTransition.History.Safe.Proof 1
      ⟨0x2013f7,rs,(cmpSpec (memLoad m (rs[7]+712) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr p + 712 = fieldAddr p 712 from rfl]
    refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip2013f7 rfl sameMx)
      0x2015d4 0x2013fd (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

theorem forkDenySafe (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    SysTransition.History.Safe.Proof 2 ⟨0x2015d4,rs,fl,m⟩ (Denied rs m 0xffffffffffffffff) := by
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2015d4 rfl sameMx) with [sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip2015db rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using ret
  apply AvoidCert.done
  simp only [sp]
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem forkPidSafe (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) :
    SysTransition.History.Safe.Proof 2 ⟨0x201404,rs,fl,m⟩
      (· = ⟨if 0x7ffffffe < (memLoad m 0x20d1f4 32).toNat then 0x2015db else 0x201414,
         rs,(cmpSpec (memLoad m 0x20d1f4 32) 0x7ffffffe).store fl,m⟩) := by
  refine AvoidCert.issue (stamp _ _ SlotModel.DwordCompare.ip201404 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs 0x20d1f4 4
    direct_bounds
  · change SysTransition.History.Safe.Proof 1
      ⟨0x20140e,rs,(cmpSpec (memLoad m 0x20d1f4 32) 0x7ffffffe).store fl,m⟩ _
    refine AvoidCert.jcc32 (stamp _ _ SlotModel.DwordCompare.ip20140e rfl sameMx)
      0x2015db 0x201414 (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq]
    rfl

theorem forkStartSafe (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (p : Fin 16)
    (caller : rs[7] = entryAddr p) (can : memLoad m (fieldAddr p 712) 32 ≠ 0) :
    SysTransition.History.Safe.Proof 5 ⟨0x2013f0,rs,fl,m⟩ (ForkStart rs m) := by
  apply AvoidCert.bind (k := 3) (forkCompareSafe rs fl m p caller)
  rintro _ rfl
  unfold tested
  rw [ite_eq_right can]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013fd rfl sameMx) with []
  apply AvoidCert.weaken (forkPidSafe _ _ _)
  rintro _ rfl
  refine ⟨rfl,by simp,?_,rfl⟩
  intro t ht keep
  simp at keep
  simp [Ne.symm keep]

theorem forkFullSafe (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (p : Fin 16)
    (caller : rs[7] = entryAddr p) (can : memLoad m (fieldAddr p 712) 32 ≠ 0)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae) (full : pidFull m) :
    SysTransition.History.Safe.Proof 6 ⟨0x2013f0,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff5) := by
  apply AvoidCert.bind (k := 1) (forkStartSafe rs fl m p caller can)
  intro v h
  have pc := h.pc
  rw [ite_eq_left full] at pc
  have stack := (h.keep 4 (by decide) (by decide)).trans sp
  apply AvoidCert.atPc pc
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip2015db rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [stack]
  · rw [stack,h.ram]
    exact ret
  apply AvoidCert.done
  refine ⟨rfl,by simp [stack],by simpa using h.ax,?_,h.ram⟩
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.2]
  exact h.keep t ht (by simp [keep.1])

theorem forkRejected (f : Fresh p x y) (keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs)
    (mem : u.ram = SysTransition.pushed y) {v : Addr} (d : Denied u.regs u.ram v z) :
    Rejected y 0x200cae v z := by
  refine ⟨d.pc,d.value,?_,?_,?_,?_,d.memory.trans mem⟩
  · rw [d.sp,f.spAt]
    rfl
  · exact (d.keep 5 (by decide) (by decide)).trans (keep 5 (by decide) (by decide))
  · exact (d.keep 7 (by decide) (by decide)).trans (keep 7 (by decide) (by decide))
  · intro t ht hn
    simp at hn
    exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))

variable [Kernel.Proofs.NetworkConfig]

theorem forkRoleZero (o : Origin s j p ip x) (f : Fresh p x y)
    (mem : u.ram = SysTransition.pushed y) :
    memLoad u.ram (fieldAddr p 712) 32 = (field (s j) p lm.procCanForkOff).toBitVec := by
  have role : Frame RoleBytes (s j).cpu.external u.ram := by
    rw [mem]
    exact (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
  exact (role.load (n := 32) (role_inside p (off := 712) (by decide) (by decide))).trans
    (field_load (s j) p (off := 712) (by decide))

theorem forkDeniedAnswer (o : Origin s j p ip x) (nr : regRax (s j).cpu = 22)
    (closed : field (s j) p lm.procCanForkOff = 0) :
    SysTransition.History.Safe.Proof 201 x (Answer p x 0xffffffffffffffff) := by
  apply AvoidCert.bind (k := 18) (fork_route o nr)
  rintro u ⟨target,y,f,keep,mem⟩
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have arg : u.regs[7] = entryAddr p := (keep 7 (by decide) (by decide)).trans f.proc
  have zero : memLoad u.ram (fieldAddr p 712) 32 = 0 := by
    rw [forkRoleZero o f mem,closed]
    rfl
  have ret : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  apply AvoidCert.atPc target
  apply AvoidCert.bind (k := 16) (forkCompareSafe _ _ _ p arg)
  rintro _ rfl
  unfold tested
  rw [ite_eq_left zero]
  apply AvoidCert.bind (k := 14) (forkDenySafe _ _ _ sp ret)
  intro z d
  exact SysTransition.History.Safe.Rejected.answer (forkRejected f keep mem d) f o (by decide)

theorem forkFullAnswer (o : Origin s j p ip x) (nr : regRax (s j).cpu = 22)
    (can : field (s j) p lm.procCanForkOff ≠ 0)
    (full : pidFull x.ram) :
    SysTransition.History.Safe.Proof 203 x (Answer p x 0xfffffffffffffff5) := by
  apply AvoidCert.bind (k := 20) (fork_route o nr)
  rintro u ⟨target,y,f,keep,mem⟩
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have arg : u.regs[7] = entryAddr p := (keep 7 (by decide) (by decide)).trans f.proc
  have nz : memLoad u.ram (fieldAddr p 712) 32 ≠ 0 := by
    rw [forkRoleZero o f mem]
    intro h
    exact can (UInt32.toBitVec_inj.mp (h.trans rfl))
  have ret : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  have full' : pidFull u.ram := by
    unfold pidFull at *
    rw [fork_counter (f.callFrame (z := u) mem (Direct.Matches.refl u))]
    exact full
  apply AvoidCert.atPc target
  apply AvoidCert.bind (k := 14) (forkFullSafe _ _ _ p arg nz sp ret full')
  intro z d
  exact SysTransition.History.Safe.Rejected.answer (forkRejected f keep mem d) f o (by decide)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
