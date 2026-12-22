import Kernel.Proofs.NicBarNetPrefix
import Kernel.Proofs.AssemblyDriverCheckedOrigin
import Kernel.Proofs.AssemblyDriverCheckedPlan
import Kernel.Proofs.NicBarNetTxPassive
import Kernel.Proofs.AssemblyStrongDispatch

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Checked
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

slot_driver_checked Safe.routeNetTx
slot_driver_checked Safe.routeNetRx
slot_driver_checked Safe.select_raw
slot_driver_checked Safe.tail_call
slot_driver_checked Safe.pointer_check
slot_driver_checked Safe.gate_step
slot_driver_checked Safe.check_current
slot_driver_checked Safe.check_state
slot_driver_checked Safe.check_cap
slot_driver_checked Safe.reload_service
slot_driver_checked Safe.raw_branch
slot_driver_checked Safe.tail2084d4
slot_driver_checked Safe.tail2084fe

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

theorem networkPrefix (src : AtDispatchEntry w e sig b j 0 ip k a)
    (he : EnvValid c6iMetalLayout e)
    (svc : Transport.service lm (traceWith e sig b) j)
    (raw : regRax (traceWith e sig b j).cpu = 34 ∨ regRax (traceWith e sig b j).cpu = 35) :
    Resume.PlanCost e sig (Step w e sig) 195 k a (fun l c =>
      Span e sig (Step w e sig) k a l c ∧ k+195 ≤ l ∧
      SlotModel.Selected w e 0 c ∧ Kept a c ∧ DataKept a c ∧
      ∃ z, (∃ y, Fresh 0 (view a) y ∧
        Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae z ∧
        z.regs[7] = 0x20d210 ∧ z.regs[6] = regRdi (traceWith e sig b j).cpu ∧
        z.regs[2] = regRsi (traceWith e sig b j).cpu) ∧ Matches z (view c)) :=
  (follow (k := k) (sig := sig) he src.selected (networkCert src.origin svc raw) (.refl _)).history

theorem Step.passive {c : PlatformState} {o : StepObs} (hw : valid w)
    (h : Step w e sig k a c o) : NetRow.PassiveTick w e sig b k a c o :=
  ⟨h.guarded hw,Assembly.Slice.StrongTick.history h.1.1 b,h.2,h.1.2,h.1.1.request.guards,
    h.1.1.request.kernel.root,h.1.1.request.kernel.priv.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Checked
