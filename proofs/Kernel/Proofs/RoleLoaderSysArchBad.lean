import Kernel.Proofs.RoleLoaderSysArch
import Kernel.Proofs.SlotModelHistoryGetpid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysArch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n : Nat} {b a d : PlatformState} {i : Fin 16} {ip : Addr}
  {s : TraceStates} {x y z u : View}

def einval : Addr := 0xffffffffffffffea

def Bad (s : TraceStates) (j : Nat) : Prop :=
  ¬ Direct.ProcessRun.ArchPrctlOk (regRdi (s j).cpu) (regRsi (s j).cpu)

structure ArchRoute (s : TraceStates) (j : Nat) (i : Fin 16) (x u : View) : Prop where
  target : u.pc = 0x2013a0
  code : u.regs[6] = regRdi (s j).cpu
  addr : u.regs[2] = regRsi (s j).cpu
  fresh : ∃ y, Fresh i x y ∧ KeepsRegs [0,1,2,6,8,9] y.regs u.regs ∧ u.ram = pushed y

theorem archRoute (o : Origin s j i ip x) (nr : regRax (s j).cpu = 21) :
    History.Safe.Proof 183 x (ArchRoute s j i x) := by
  apply AvoidCert.bind (k := 21) (History.LoaderBoundary.protectedOrigin o)
  intro y f
  have user := f.user _ o.regs
  have num := user.1.trans nr
  have route : History.Safe.Route 0x2082af 0x20847c (number y) 10 :=
    num.symm ▸ History.Safe.routeArchPrctl
  apply AvoidCert.bind (k := 2) (History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (History.Safe.tail20847c h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  refine ⟨pc,?_,?_,y,f,regs ▸ h.toArgs.restored,mem.trans h.mem⟩
  · rw [regs]
    exact (popped_keep z 6 (by decide) (by decide)).trans (h.first.trans user.2.1)
  · rw [regs]
    exact (popped_keep z 2 (by decide) (by decide)).trans (h.second.trans user.2.2.1)

structure ArchBad (rs : Direct.ProcessRun.Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x200cae
  value : z.regs[0] = einval
  sp : z.regs[4] = rs[4]+8
  keep : KeepsRegs [0,1,4] rs z.regs
  ram : z.ram = m

omit [Kernel.Proofs.NetworkConfig] in
theorem shrZero (old : StatusFlags) (o af : Bool) (v fl : BitVec 64) :
    condHolds 5 (StatusFlags.ofRFLAGS ((shrSpec old o af 47 v).snd.store fl)) =
      !(v >>> 47 == 0#64) := by
  rw [StatusFlags.ofRFLAGS_store]
  rfl

def badCost (code : Addr) : Nat := if code = 0x1002 then 7 else 4

omit [Kernel.Proofs.NetworkConfig] in
theorem archBad (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (bad : ¬ Direct.ProcessRun.ArchPrctlOk rs[6] rs[2]) :
    History.Safe.Proof (badCost rs[6]) ⟨0x2013a0,rs,fl,m⟩ (ArchBad rs m) := by
  by_cases code : rs[6] = 0x1002
  · have high : ¬ rs[2] >>> 47 = 0#64 := fun low => bad ⟨code,low⟩
    rw [badCost,ite_eq_left code]
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013a0 rfl sameMx) with []
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013a7 rfl sameMx) with []
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip2013ae rfl sameMx)
      0x2013e9 0x2013b0 (by decide) (by decide) (by decide) rfl ?_
    simp only [StatusFlags.ofRFLAGS_store,neq_branch,code]
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013b0 rfl sameMx) with []
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013b3 rfl sameMx) with []
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip2013b7 rfl sameMx)
      0x2013e9 0x2013b9 (by decide) (by decide) (by decide) rfl ?_
    refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip2013e9 rfl sameMx)
      0x200cae (by decide) (by
        simp only [shrZero]
        simp_all) ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [sp]
    · simpa [sp] using ret
    apply AvoidCert.done
    refine ⟨rfl,by simp [einval],by simp [sp],?_,rfl⟩
    intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]
  · rw [badCost,ite_eq_right code]
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013a0 rfl sameMx) with []
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013a7 rfl sameMx) with []
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip2013ae rfl sameMx)
      0x2013e9 0x2013b0 (by decide) (by decide) (by decide) rfl ?_
    refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip2013e9 rfl sameMx)
      0x200cae (by decide) (by
        simp only [StatusFlags.ofRFLAGS_store,neq_branch]
        simp_all) ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [sp]
    · simpa [sp] using ret
    apply AvoidCert.done
    refine ⟨rfl,by simp [einval],by simp [sp],?_,rfl⟩
    intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.2]

omit [Kernel.Proofs.NetworkConfig] in
theorem ArchRoute.rejected (h : ArchRoute s j i x u) (bad : Bad s j) :
    ∃ y, Fresh i x y ∧ History.Safe.Proof (badCost (regRdi (s j).cpu)) u
      (Rejected y 0x200cae einval) := by
  obtain ⟨target,code,addr,y,f,keep,mem⟩ := h
  have sp := (keep 4 (by decide) (by decide)).trans f.spAt
  have ret : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  have bad' : ¬ Direct.ProcessRun.ArchPrctlOk u.regs[6] u.regs[2] := by
    rw [code,addr]; exact bad
  refine ⟨y,f,?_⟩
  rw [← code]
  apply AvoidCert.atPc target
  apply (archBad u.regs u.flags u.ram sp ret bad').weaken
  intro z r
  have kept : KeepsRegs [0,1,2,4,6,8,9] y.regs z.regs := by
    intro t ht other
    simp at other
    exact (r.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  refine ⟨r.pc,r.value,?_,kept 5 (by decide) (by decide),kept 7 (by decide) (by decide),kept,
    r.ram.trans mem⟩
  rw [r.sp,sp,← f.spAt]

def rejectedCost (s : TraceStates) (j : Nat) : Nat := 183 + (badCost (regRdi (s j).cpu) + 14)

theorem rejectedAnswer (o : Origin s j i ip x) (nr : regRax (s j).cpu = 21) (bad : Bad s j) :
    History.Safe.Proof (rejectedCost s j) x (Answer i x einval) := by
  apply AvoidCert.bind (archRoute o nr)
  intro u h
  obtain ⟨y,f,run⟩ := h.rejected bad
  exact run.bind fun _ d => History.Safe.Rejected.answer d f o (by unfold einval; decide)

end Kernel.Proofs.Direct.SlotModel.SysArch
