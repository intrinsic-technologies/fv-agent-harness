import Kernel.Proofs.SlotModelAuthorized
import Kernel.Proofs.SysTransitionHistoryRefusal
import Kernel.Proofs.SlotModelHistoryPlan

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

slot_history Safe.gate_step
slot_history Safe.check_current
slot_history Safe.check_state
slot_history Safe.check_cap
slot_history Safe.reload_service
slot_history Safe.raw_branch
slot_history Safe.tail2084d4
slot_history Safe.tail2084fe

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k n : Nat}
  {b a : PlatformState} {ip ret : Addr} {s : TraceStates} {i : Fin 16} {x y : View}

theorem callNet (call : Caller i ret x) (h : Args x y) (more : extra x y)
    (nr : n = 34 ∨ n = 35) (pc : y.pc = popSite n) :
    Safe.Proof 2 y (Handler x n ret) := by
  have tail : Safe.TailCall (popSite n) (handler n) := by
    rcases nr with rfl | rfl
    · exact Safe.tail2084d4
    · exact Safe.tail2084fe
  refine (tail pc (h.stack call)).weaken ?_
  rintro z ⟨dest,regs,mem,_⟩
  have same : KeepsRegs [0,1,2,6,8,9] x.regs z.regs := regs ▸ h.restored
  have sp := same 4 (by decide) (by decide)
  have stable (j : Nat) (hj : j < 32) (h45 : j ∉ [4,5]) : z.regs[j] = y.regs[j] := by
    rw [regs]
    exact popped_keep y j hj h45
  refine ⟨dest,?_,same,mem.trans h.mem,?_⟩
  · intro low
    refine ⟨same 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.first,
      (stable 2 (by decide) (by decide)).trans h.second,
      (stable 1 (by decide) (by decide)).trans h.third,?_,sp,rfl⟩
    intro mm
    exact ⟨(stable 8 (by decide) (by decide)).trans (more mm).1,
      (stable 9 (by decide) (by decide)).trans (more mm).2⟩
  · rw [sp,mem,h.mem,call.returnWord]

theorem rawAllowed (call : Caller i ret x) (nr : number x = 34 ∨ number x = 35)
    (allow : Permitted i x) : Safe.Proof 33 x (Handler x (number x).toNat ret) := by
  obtain ⟨rfl,current,state,net⟩ := allow
  have pass := Safe.check_cap call nr current state
  rw [ite_eq_right net] at pass
  apply Safe.Cert.bind (m := 5) pass
  rintro y ⟨h,_⟩
  apply Safe.Cert.bind (m := 4) (Safe.reload_service call h)
  intro z hz
  apply Safe.Cert.bind (m := 2) (Safe.Selected.travel hz (Safe.raw_branch _ nr))
  intro u hu
  refine callNet call hu.toArgs ?_ ?_ hu.pc
  · intro mmapNr
    rw [mmapNr] at nr
    exact absurd nr (by decide)
  · rcases nr with eq | eq <;> rw [eq] <;> decide

variable [Kernel.Proofs.NetworkConfig]

theorem rawService (call : Caller i ret x) (roles : Roles s j)
    (entered : Transport.entered pin s j i) (svc : Transport.service lm s j)
    (ready : field (s j) i lm.procStateOff = 1)
    (current : ramReadU32 (s j).cpu.external lm.currentSlotAddr = i.val.toUInt32)
    (fr : Frame GuardBytes (s j).cpu.external x.ram)
    (raw : regRax (s j).cpu = 34 ∨ regRax (s j).cpu = 35)
    (savedNr : number x = regRax (s j).cpu)
    (first : saved x 0x248 = regRdi (s j).cpu) (second : saved x 0x250 = regRsi (s j).cpu) :
    Safe.Proof 33 x (fun y => Handler x (regRax (s j).cpu).toNat ret y ∧
      y.regs[7] = 0x20d210 ∧ y.regs[6] = regRdi (s j).cpu ∧ y.regs[2] = regRsi (s j).cpu) := by
  have ok := (permitted_iff roles entered ready current fr).mpr svc
  refine (rawAllowed call (savedNr.symm ▸ raw) ok).weaken ?_
  intro y out
  have args := out.args 0
  rw [savedNr] at out
  exact ⟨out,(out.keep 7 (by decide) (by decide)).trans
    (call.proc.trans ((proc_zero i).mpr ok.1)),args.2.1.trans first,args.2.2.1.trans second⟩

theorem networkCert (orig : SysTransition.Origin s j 0 ip x)
    (svc : Transport.service lm s j)
    (raw : regRax (s j).cpu = 34 ∨ regRax (s j).cpu = 35) :
    Safe.Proof 195 x (fun z => ∃ y, Fresh 0 x y ∧ Handler y (regRax (s j).cpu).toNat 0x200cae z ∧
      z.regs[7] = 0x20d210 ∧ z.regs[6] = regRdi (s j).cpu ∧ z.regs[2] = regRsi (s j).cpu) := by
  apply AvoidCert.bind (k := 33) (LoaderBoundary.protectedOrigin orig)
  intro y h
  obtain ⟨nr,di,si,_⟩ := h.user _ orig.regs
  exact (rawService h.toCaller orig.roles orig.entered svc orig.runnable orig.current
    (orig.guards.trans h.guards) raw nr di si).weaken fun _ post => ⟨y,h,post⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
