import Kernel.Proofs.RunNmiUserInput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions InterruptReplay
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000

variable {a b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16}

def userCpu (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (b d : PlatformState) :=
  leaveUser b.cpu (input e (raiseSignal (sig (k+1)) d))

omit [Kernel.Proofs.NetworkConfig] in
theorem userResumes (h : UserRun.Source i b) (reg : SavedRegs b.cpu a.cpu)
    (lv : Nmi.LiveServiced w e a (leaveUser b.cpu (input e a)) c r) : ResumesAs b.cpu c.cpu := by
  have seg : Segments a.cpu := reg.data ⟨h.segments.ds,h.segments.es,h.segments.fs,
    h.segments.gs,h.segments.fsBase,h.segments.gsBase⟩
  rw [lv.cpu]
  exact ⟨h.slot.user.cpl.symm,rfl,reg.restore,saved_mask b.cpu,reg.fp,reg.cr2,reg.dr6,
    h.roles.cs.symm,h.roles.ss.symm,(base_eq seg.fs seg.fsBase).trans (congrArg Get_Segment_Base reg.fs),
    (base_eq seg.gs seg.gsBase).trans (congrArg Get_Segment_Base reg.gs),reg.sys⟩

theorem Arrival.controls (ar : Arrival w e sig k b d o) : UserState.Preserves b.cpu d.cpu := by
  rw [ar.cpu]
  unfold deliveryCpu
  rcases sig k with _ | (_ | _) <;> exact
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem userControls (ar : Arrival w e sig k b d o)
    (lv : Nmi.LiveServiced w e (raiseSignal (sig (k+1)) d) (userCpu e sig k b d) c r) :
    UserState.Preserves b.cpu c.cpu := by
  have h := ar.controls
  have reg := ar.saved.raise (sig (k+1))
  rw [lv.cpu]
  refine ⟨reg.sys,?_,?_,?_,?_,?_,reg.mx⟩
  all_goals unfold userCpu
  · rcases sig (k+1) with _ | (_ | _) <;> exact h.pat
  · rcases sig (k+1) with _ | (_ | _) <;> exact h.deft
  · rcases sig (k+1) with _ | (_ | _) <;> exact h.fixed
  · rcases sig (k+1) with _ | (_ | _) <;> exact h.base
  · rcases sig (k+1) with _ | (_ | _) <;> exact h.mask

omit [Kernel.Proofs.NetworkConfig] in
theorem userSegments (h : UserRun.Source i b) (reg : SavedRegs b.cpu a.cpu)
    (lv : Nmi.LiveServiced w e a (leaveUser b.cpu (input e a)) c r) :
    UserInstr.Segments c.cpu := by
  have g : UserInstr.Segments (input e a) :=
    h.segments.transfer reg.ds reg.es reg.fs reg.gs
  rw [lv.cpu]
  exact (invalidateSegments g).transfer rfl rfl rfl rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem cleanIopl (f : Addr) : (PrepNmi.clean f).extractLsb' 12 2 = f.extractLsb' 12 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ne : 12 + j ≠ 16 := by omega
  simp only [PrepNmi.clean,BitVec.getLsbD_extractLsb',getLsbD_setSlice_one _ _ _ _ ne]

omit [Kernel.Proofs.NetworkConfig] in
theorem userFlags (h : UserRun.Source i b) :
    let f := expectedNmiSavedRflags b.cpu
    f.extractLsb' 12 2 = 0 ∧ f.extractLsb' 9 1 = 0 ∧ f.extractLsb' 17 1 = 0 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← cleanIopl,PrepNmi.clean_saved,cleanIopl,h.slot.user.iopl]
  · rw [← PrepNmi.clean_bit _ 9 (by decide),PrepNmi.clean_saved,
      PrepNmi.clean_bit _ 9 (by decide),h.masked]
  · rw [← PrepNmi.clean_bit _ 17 (by decide),PrepNmi.clean_saved,
      PrepNmi.clean_bit _ 17 (by decide),h.vm]

theorem Arrival.userEvent (ar : Arrival w e sig k b d o)
    (lv : Nmi.LiveServiced w e (raiseSignal (sig (k+1)) d) (userCpu e sig k b d) c r) :
    UserRun.DispatchEvent c.cpu := by
  have eq : c.cpu.Current_Event = (raiseSignal (sig (k+1)) d).cpu.Current_Event := by
    rw [lv.cpu]; rfl
  unfold UserRun.DispatchEvent
  rw [eq]
  rcases sig (k+1) with _ | (_ | _)
  · exact .inl ar.cleared
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

theorem userPost (h : UserRun.Source i b) (ar : Arrival w e sig k b d o)
    (back : let y := raiseSignal (sig (k+1)) d
            ReturningUser (bindAt e y) b.cpu (input e y))
    (lv : Nmi.LiveServiced w e (raiseSignal (sig (k+1)) d) (userCpu e sig k b d) c r)
    (trip : Resume.RoundTrip w e sig k b d c o r) : UserRun.Source i c := by
  letI : Bindings := bindAt e (raiseSignal (sig (k+1)) d)
  have q := back.armed.ready
  have regs := ar.saved.raise (sig (k+1))
  have flags := userFlags h
  have cpu : UserState.User c.cpu := by
    rw [lv.cpu]
    exact ⟨rfl,(show ucs.selector.extractLsb' 0 2 = 3 by decide),ucs_flat,flags.1,q.active,back.restore.vmx⟩
  have roles : SysTransition.UserRoles c.cpu := by
    rw [lv.cpu]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ucs_flat⟩
  refine ⟨h.slot.transfer (userControls ar lv) (userProtected ar.world trip) cpu,
    userMemory ar.world trip h.memory (lv.backed ar.world back.restore.saved.backed),
    roles,userSegments h regs lv,?_,?_,ar.userEvent lv,?_,trip.restore.unblocked,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [lv.cpu]
  · rfl
  · rfl
  · exact q.sti
  · exact flags.2.1
  · exact flags.2.2
  · exact back.armed.cpu.aet
  · exact q.taskSwitch
  · exact q.breakpoint
  · exact q.busLock
  · exact q.msr
  · exact (congrArg (fun x => BitVec.extractLsb' 2 1 x) regs.debugctl).trans h.busOff
  · exact h.canonical

end Kernel.Proofs.Direct.RunNmi
