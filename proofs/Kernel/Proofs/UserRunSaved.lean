import Kernel.Proofs.UserRunTrap

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def UserSaved (c : PlatformState) : Prop :=
  ∃ (v : Int) (hv : UserFault.Hardware v) (d : UserFault.Payload) (bus : Uart.Bus),
    c.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries (UserFault.index v hv) ∧ regRsp c.cpu = trapRsp v ∧
    d.debug = (v == 1) ∧ d.cs = 0x2b ∧ d.error.isSome = UserFault.withError v ∧
    Frame (TrapFrameBytes c6iMetalLayout) (d.stores bus).ram c.cpu.external

def SavedCpu (t : BusCpu) : Prop :=
  ∃ (v : Int) (hv : UserFault.Hardware v) (d : UserFault.Payload) (bus : Uart.Bus),
    t.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries (UserFault.index v hv) ∧ regRsp t = trapRsp v ∧
    d.debug = (v == 1) ∧ d.cs = 0x2b ∧ d.error.isSome = UserFault.withError v ∧
    t.external = d.stores bus

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {i : Fin 16} {s t : BusCpu}

theorem SavedCpu.completed (h : SavedCpu t) : SavedCpu (UserFault.completed t) := by
  obtain ⟨v,hv,d,u,rip,rsp,debug,cs,err,eq⟩ := h
  exact ⟨v,hv,d,u,rip,rsp,debug,cs,err,eq⟩

theorem SavedCpu.fault (h : SavedCpu t) (before : BusCpu) : SavedCpu (faultExit before t) := by
  obtain ⟨v,hv,d,u,rip,rsp,debug,cs,err,eq⟩ := h
  unfold faultExit
  split <;> exact ⟨v,hv,d,u,rip,rsp,debug,cs,err,eq⟩

theorem vector_saved (s : BusCpu) (v : Int) (hv : UserFault.Hardware v)
    (d : UserFault.Payload) (debug : d.debug = (v == 1)) (cs : d.cs = 0x2b)
    (err : d.error.isSome = UserFault.withError v) :
    SavedCpu (UserFault.vectorEnd s (UserFault.index v hv) d) := by
  refine ⟨v,hv,d,s.external,rfl,?_,debug,cs,err,?_⟩
  · change (Vector.set s.GPR (gprIndex 4) d.sp)[4] = _
    rw [Vector.getElem_set,ite_eq_left (by rfl)]
    exact payload_sp d v debug err
  · simp only [UserFault.vectorEnd]

theorem fault_saved (before : BusCpu) (cs : s.CS.selector = 0x2b) (lam : Bool)
    (info : Exception_Info) (hv : UserFault.Hardware info.vector) :
    SavedCpu (faultExit before (UserFault.faultExit s lam info hv)) := by
  apply SavedCpu.fault
  unfold UserFault.faultExit
  apply SavedCpu.completed
  apply vector_saved _ _ _ _ rfl
  · change s.CS.selector.zeroExtend 64 = _
    rw [cs]
    rfl
  · unfold UserFault.exceptionFrame UserFault.Payload.ofState
    cases UserFault.withError info.vector <;> rfl

theorem int1_saved (ip : Addr) (cs : s.CS.selector = 0x2b) :
    SavedCpu (UserFault.int1Exit s ip) := by
  have hv : UserFault.Hardware 1 := by unfold UserFault.Hardware; decide
  refine vector_saved s 1 hv (UserFault.Payload.ofState s true s.RFLAGS ip none) rfl ?_ rfl
  change s.CS.selector.zeroExtend 64 = _
  rw [cs]
  rfl

theorem SavedCpu.normal (h : SavedCpu t) (before : BusCpu) (branch : t.Branch_Taken = true) :
    SavedCpu (normalExit before t) := by
  obtain ⟨v,hv,d,u,rip,rsp,debug,cs,err,eq⟩ := h
  have target : (finishStep t).RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries (UserFault.index v hv) := by
    simpa only [finishStep,branch,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      using rip
  unfold normalExit
  split <;> exact ⟨v,hv,d,u,target,rsp,debug,cs,err,eq⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Retired.saved (r : Retired w e sig k c i t)
    (h : RunSecurity.At I w e sig b k c) (saved : SavedCpu t) :
    UserSaved (complete e (raiseSignal (sig k) c) t).1 := by
  obtain ⟨v,hv,d,u,rip,rsp,debug,cs,err,eq⟩ := saved
  have cfg := (congrArg NicState.cfg (raised_fields (sig k) c).1).trans h.cfg
  have dma := congrArg (·.dma) cfg |>.trans (entry h.boot).dma
  have bar := congrArg (·.mmioBase) cfg |>.trans (entry h.boot).bar
  refine ⟨v,hv,d,u,rip,rsp,debug,cs,err,?_⟩
  rw [← eq]
  exact device_frame_on r.step.retire r.step.ram dma bar fun _ => trap_off_nic h.boot.1

end Kernel.Proofs.Direct.UserRun
