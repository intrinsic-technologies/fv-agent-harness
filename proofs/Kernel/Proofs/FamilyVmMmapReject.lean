import Kernel.Proofs.UserAllocRunMmapSites
import Kernel.Proofs.FamilyVmReject
import Kernel.Proofs.RandomRunSlotCore
import Kernel.Proofs.SlotModelHistoryGetpid
import Kernel.Proofs.UserCopyRunSlotLeaf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
slot_rule UserAlloc.ip201190
slot_rule UserAlloc.ip201191
slot_rule UserAlloc.ip201194
slot_rule UserAlloc.ip201197
slot_rule UserAlloc.ip201199
slot_rule UserAlloc.ip20119c
slot_rule UserAlloc.ip20119f
slot_rule UserAlloc.ip2011b2
slot_rule UserAlloc.ip2011b9
slot_rule UserAlloc.ip2011ba
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh Rejected Answer number pushed
  popped_keep AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

slot_history Safe.routeMmap
slot_history Safe.mmap_arguments
slot_history Safe.tail208452

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k n : Nat} {b a : PlatformState} {i : Fin 16} {ip : Addr}
  {s : TraceStates} {x u : View}

def MmapBad (s : TraceStates) (j : Nat) : Prop :=
  regRsi (s j).cpu = 0 ∨ ((s j).cpu.GPR[10]).setWidth 32 &&& 0x20#32 = 0

structure MmapRoute (s : TraceStates) (j : Nat) (i : Fin 16) (x u : View) : Prop where
  target : u.pc = 0x201190
  len : u.regs[2] = regRsi (s j).cpu
  flags : u.regs[8] = (s j).cpu.GPR[10]
  fresh : ∃ y, Fresh i x y ∧ KeepsRegs [0,1,2,6,8,9] y.regs u.regs ∧ u.ram = pushed y

theorem mmapRoute (o : Origin s j i ip x) (nr : regRax (s j).cpu = 19) :
    SysTransition.History.Safe.Proof 185 x (MmapRoute s j i x) := by
  apply AvoidCert.bind (k := 23) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have user := f.user _ o.regs
  have num := user.1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x208444 (number y) 10 :=
    num.symm ▸ SysTransition.History.Safe.routeMmap
  apply AvoidCert.bind (k := 4)
    (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply AvoidCert.bind (k := 2) (SysTransition.History.Safe.mmap_arguments f.toCaller h)
  rintro v ⟨args,more,pc⟩
  apply (SysTransition.History.Safe.tail208452 pc (args.stack f.toCaller)).weaken
  rintro u ⟨target,regs,mem,_⟩
  refine ⟨target,?_,?_,y,f,regs ▸ args.restored,mem.trans args.mem⟩
  · rw [regs]
    exact (popped_keep v 2 (by decide) (by decide)).trans (args.second.trans user.2.2.1)
  · rw [regs]
    exact (popped_keep v 8 (by decide) (by decide)).trans ((more num).1.trans user.2.2.2.2.1)

omit [Kernel.Proofs.NetworkConfig] in
theorem anonTest (af : Bool) (v c : BitVec 32) :
    condHolds 4#4 (andSpec af v c).2 = (v &&& c == 0) := rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem anonBit : (0x20#8).signExtend 32 = 0x20#32 := by decide

omit [Kernel.Proofs.NetworkConfig] in
theorem mmapTail (rs : Direct.ProcessRun.Regs) (m : Ram)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (regs : Direct.ProcessRun.Regs) (fl : Addr) (ram : Ram)
    (top : regs[4] = 0x123ff10) (keep : KeepsRegs [0,4,5] rs regs)
    (mem : ram = memStore m 0x123ff10 rs[5]) :
    SysTransition.History.Safe.Proof 3 ⟨0x2011b2,regs,fl,ram⟩ (MunmapBad rs m) := by
  subst mem
  slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip2011b2 rfl sameMx) with [top]
  slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip2011b9 rfl sameMx) with [top]
  · slot_guard [top]
  refine AvoidCert.retTo (stamp _ _ SlotModel.UserAlloc.ip2011ba rfl sameMx)
    0x200cae (by decide) (by first | rfl | simp) ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [top]
  · simpa [top] using retWord ret rs[5]
  apply AvoidCert.done
  refine ⟨rfl,by simp [einval],?_,?_,by first | rfl | simp [top]⟩
  · simp [sp]
  · intro t ht other
    simp at other
    by_cases bp : t = 5
    · subst t
      simp
    · have hk := keep t ht (by simp [other.1,other.2,bp])
      simp [Ne.symm other.1,Ne.symm other.2,Ne.symm bp,hk]

def mmapCost (len : Addr) : Nat := if len = 0 then 7 else 10

omit [Kernel.Proofs.NetworkConfig] in
theorem mmapBad (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (bad : rs[2] = 0 ∨ rs[8].setWidth 32 &&& 0x20#32 = 0) :
    SysTransition.History.Safe.Proof (mmapCost rs[2]) ⟨0x201190,rs,fl,m⟩ (MunmapBad rs m) := by
  by_cases hl : rs[2] = 0
  · rw [mmapCost,ite_eq_left hl]
    slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip201190 rfl sameMx) with [sp]
    · slot_guard [sp]
    · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
    slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip201191 rfl sameMx) with [sp]
    slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip201194 rfl sameMx) with []
    apply AvoidCert.jcc (stamp _ _ SlotModel.UserAlloc.ip201197 rfl sameMx)
      0x2011b2 0x201199 (by decide +kernel) rfl (by decide)
    · first | rfl | simp
    direct_normalize
    refine AvoidCert.atPc (pc := 0x2011b2) (by simp [testZero,hl]) ?_
    refine mmapTail rs m sp ret _ _ _ ?_ ?_ ?_
    · simp [sp]
    · intro t ht other
      simp at other
      simp [Ne.symm other.1,Ne.symm other.2.1,Ne.symm other.2.2]
    · first | rfl | simp [sp]
  · have hf : rs[8].setWidth 32 &&& 0x20#32 = 0 := bad.resolve_left hl
    rw [mmapCost,ite_eq_right hl]
    slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip201190 rfl sameMx) with [sp]
    · slot_guard [sp]
    · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
    slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip201191 rfl sameMx) with [sp]
    slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip201194 rfl sameMx) with []
    apply AvoidCert.jcc (stamp _ _ SlotModel.UserAlloc.ip201197 rfl sameMx)
      0x2011b2 0x201199 (by decide +kernel) rfl (by decide)
    · first | rfl | simp
    direct_normalize
    refine AvoidCert.atPc (pc := 0x201199) (by simp [testZero]; exact hl) ?_
    slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip201199 rfl sameMx)
      with [Direct.PrepCert.Form.move32X]
    all_goals try simp [Direct.PrepCert.Form.move32X]
    slot_avoid_step (stamp _ _ SlotModel.UserAlloc.ip20119c rfl sameMx)
      with [Direct.PrepMap.and32Imm8,Direct.UserAlloc.and_value]
    all_goals try simp [Direct.PrepMap.and32Imm8,Direct.UserAlloc.and_value]
    apply AvoidCert.jcc (stamp _ _ SlotModel.UserAlloc.ip20119f rfl sameMx)
      0x2011b2 0x2011a1 (by decide +kernel) rfl (by decide)
    · first | rfl | simp
    direct_normalize
    refine AvoidCert.atPc (pc := 0x2011b2) (by simp [anonTest,hf]) ?_
    refine mmapTail rs m sp ret _ _ _ ?_ ?_ ?_
    · simp [sp]
    · intro t ht other
      simp at other
      simp [Ne.symm other.1,Ne.symm other.2.1,Ne.symm other.2.2]
    · first | rfl | simp [sp]

omit [Kernel.Proofs.NetworkConfig] in
theorem MmapRoute.rejected (h : MmapRoute s j i x u) (bad : MmapBad s j) :
    ∃ y, Fresh i x y ∧ SysTransition.History.Safe.Proof (mmapCost (regRsi (s j).cpu)) u
      (Rejected {y with ram := pushed y} 0x200cae einval) := by
  obtain ⟨target,len,flags,y,f,keep,mem⟩ := h
  have sp := (keep 4 (by decide) (by decide)).trans f.spAt
  have ret : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  have bad' : u.regs[2] = 0 ∨ u.regs[8].setWidth 32 &&& 0x20#32 = 0 := by
    rw [len,flags]
    exact bad
  refine ⟨y,f,?_⟩
  rw [← len]
  apply AvoidCert.atPc target
  apply (mmapBad u.regs u.flags u.ram sp ret bad').weaken
  intro z r
  have kept : KeepsRegs [0,1,2,4,6,8,9] y.regs z.regs := by
    intro t ht other
    simp at other
    exact (r.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  refine ⟨r.pc,r.value,?_,kept 5 (by decide) (by decide),kept 7 (by decide) (by decide),kept,?_⟩
  · change z.regs[4] = y.regs[4]+8
    rw [r.sp,sp,← f.spAt]
  · change z.ram = memStore (pushed y) (y.regs[4]-8) y.regs[5]
    rw [r.ram,mem,keep 5 (by decide) (by decide),f.spAt]
    rfl

def mmapRejectCost (s : TraceStates) (j : Nat) : Nat := 185 + (mmapCost (regRsi (s j).cpu) + 14)

theorem mmapRejectedAnswer (o : Origin s j i ip x) (nr : regRax (s j).cpu = 19)
    (bad : MmapBad s j) :
    SysTransition.History.Safe.Proof (mmapRejectCost s j) x (Answer i x einval) := by
  apply AvoidCert.bind (mmapRoute o nr)
  intro u h
  obtain ⟨y,f,run⟩ := h.rejected bad
  exact run.bind fun _ d =>
    SysTransition.History.Safe.Rejected.answer d f.afterPush o (by unfold einval; decide)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
