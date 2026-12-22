import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.ProcessRunDispatch

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

slot_history Safe.Rejected.answer

variable {i : Fin 16} {x y z u v : View} {s : TraceStates} {j : Nat} {ip : Addr}

theorem getpid (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (caller : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    Safe.Proof 5 ⟨0x201e50,rs,fl,m⟩
      (GetpidPost rs fl m (memLoad m (fieldAddr i lm.procPidOff) 32)) := by
  have readPid : memLoad (memStore m 0x123ff10 rs[5]) (entryAddr i + 692) 32 =
      memLoad m (fieldAddr i lm.procPidOff) 32 := by
    apply read_past
    change Separate 0x123ff10 8 (fieldAddr i 692) 4
    unfold Separate
    rw [field_nat i (by decide)]
    simp
    omega
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201e50 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201e51 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201e54 rfl sameMx) with [sp]
  · rw [caller]
    exact SlotModel.ProcessRun.proc_input i (off := 692) (n := 4) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201e5a rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201e5b rfl sameMx) with [sp]
  · slot_guard [sp]
  apply AvoidCert.done
  simp only [caller]
  refine ⟨ret,by simp,?_,?_,rfl,rfl⟩
  · simpa using congrArg (BitVec.setWidth 64) readPid
  · intro j hj h0 h4
    by_cases h5 : j = 5
    · subst j
      simp
    · simp [Ne.symm h0,Ne.symm h4,Ne.symm h5]

def pid (s : TraceStates) (j : Nat) (i : Fin 16) : Addr :=
  (field (s j) i lm.procPidOff).toBitVec.setWidth 64

variable [Kernel.Proofs.NetworkConfig]

theorem pidLoad (o : Origin s j i ip x) (f : Fresh i x y) :
    (memLoad (pushed y) (fieldAddr i lm.procPidOff) 32).setWidth 64 = pid s j i := by
  have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
  exact congrArg (BitVec.setWidth 64)
    ((fr.load (n := 32) (role_inside i (off := lm.procPidOff) (by decide) (by decide))).trans
      (field_load (s j) i (off := lm.procPidOff) (by decide)))

theorem pidReply (o : Origin s j i ip x) (f : Fresh i x y)
    (keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs) (memory : u.ram = pushed y)
    (g : GetpidPost u.regs u.flags u.ram (memLoad u.ram (fieldAddr i lm.procPidOff) 32) v) :
    Rejected {y with ram := pushed y} 0x200cae (pid s j i) v := by
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (g.rest t ht (by omega) (by omega)).trans (keep t ht (by simp; omega))
  refine ⟨g.pc,?_,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),same,?_⟩
  · rw [g.result,memory]
    exact pidLoad o f
  · change v.regs[4] = y.regs[4]+8
    rw [g.sp,f.spAt]
    rfl
  · change v.ram = memStore (pushed y) (y.regs[4]-8) y.regs[5]
    rw [g.memory,memory,keep 5 (by decide) (by decide),f.spAt]
    rfl

theorem afterPop (o : Origin s j i ip x) (f : Fresh i x y)
    (keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs) (memory : u.ram = pushed y)
    (pc : u.pc = 0x201e50) : Safe.Proof 19 u (Answer i x (pid s j i)) := by
  have sp := (keep 4 (by decide) (by decide)).trans f.spAt
  have ret : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [memory,← f.spAt]
    exact f.toCaller.returnWord
  have body : Safe.Proof 5 u
      (GetpidPost u.regs u.flags u.ram (memLoad u.ram (fieldAddr i lm.procPidOff) 32)) :=
    AvoidCert.atPc pc (getpid _ _ _ i ((keep 7 (by decide) (by decide)).trans f.proc) sp ret)
  apply AvoidCert.bind (k := 14) body
  intro v g
  have d := pidReply o f keep memory g
  exact Safe.Rejected.answer d f.afterPush o (by rw [← d.value]; exact g.nonblocking)

theorem dispatchPid (o : Origin s j i ip x) (f : Fresh i x y)
    (nr : number y = 31) : Safe.Proof 40 y (Answer i x (pid s j i)) := by
  have route : Safe.Route 0x2082af 0x2083a2 (number y) 10 := nr.symm ▸ Safe.routeGetpid
  apply AvoidCert.bind (k := 21) (Safe.select f.toCaller (by rw [nr]; decide) route)
  intro z h
  apply AvoidCert.bind (k := 19) (Safe.tail2083a2 h.pc (h.toArgs.toHeld.stack f.toCaller))
  rintro u ⟨pc,regs,mem,_⟩
  exact afterPop o f (u := u) (regs ▸ h.toArgs.restored) (mem.trans h.mem) pc

theorem getpidAnswer (o : Origin s j i ip x) (nr : regRax (s j).cpu = 31) :
    Safe.Proof 202 x (Answer i x (pid s j i)) := by
  apply AvoidCert.bind (k := 40) (LoaderBoundary.protectedOrigin o)
  intro y f
  exact dispatchPid o f ((f.user _ o.regs).1.trans nr)

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
