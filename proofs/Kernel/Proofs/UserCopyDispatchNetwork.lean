import Kernel.Proofs.UserCopyDispatchStart
import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
open Direct.LoaderBoundary (AvoidCert)
open SlotModel.SysTransition
open Direct.ProcessRun (Roles field lm)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

variable {s : TraceStates} {j : Nat} {i : Fin 16} {x : View} {ret : Addr}

theorem check_current (call : Caller 0 ret x) (nr : number x = 34 ∨ number x = 35) :
    Begins 24 x (Guarded (if memLoad x.ram 0x20d1f0 32 = 0 then 0x2084af else 0x208298) x) := by
  apply Begins.bind (k := 5) (select_raw call nr)
  intro y h
  have ptr := pointer_check h
  have eq : afterPointer x.regs[7] = 0x2084a2 := by rw [call.proc]; rfl
  rw [eq] at ptr
  apply AvoidCert.bind (k := 2) ptr
  intro z hz
  refine gate_step (fall := 0x2084af) (address := 0x20d1f0) call hz (BodySite.mk ip2084a2 rfl sameMx) (BodySite.mk ip2084a9 rfl sameMx)
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  rw [neq_branch]
  change (if !(memLoad x.ram 0x20d1f0 32 == 0) then (0x208298 : Addr) else 0x2084af) = _
  simp

theorem check_state (call : Caller 0 ret x) (nr : number x = 34 ∨ number x = 35)
    (current : memLoad x.ram 0x20d1f0 32 = 0) :
    Begins 26 x (Guarded (if memLoad x.ram 0x20d4c0 32 = 1 then 0x2084bc else 0x208298) x) := by
  have prev := check_current call nr
  rw [ite_eq_left current] at prev
  apply Begins.bind (k := 2) prev
  intro z hz
  refine gate_step (fall := 0x2084bc) (address := 0x20d4c0) call hz (BodySite.mk ip2084af rfl sameMx) (BodySite.mk ip2084b6 rfl sameMx)
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  rw [neq_branch]
  change (if !(memLoad x.ram 0x20d4c0 32 == 1) then (0x208298 : Addr) else 0x2084bc) = _
  simp

theorem check_cap (call : Caller 0 ret x) (nr : number x = 34 ∨ number x = 35)
    (current : memLoad x.ram 0x20d1f0 32 = 0) (state : memLoad x.ram 0x20d4c0 32 = 1) :
    Begins 28 x (Guarded (if memLoad x.ram 0x20d4d0 32 = 0 then 0x208298 else 0x2084c9) x) := by
  have prev := check_state call nr current
  rw [ite_eq_left state] at prev
  apply Begins.bind (k := 2) prev
  intro z hz
  refine gate_step (fall := 0x2084c9) (address := 0x20d4d0) call hz (BodySite.mk ip2084bc rfl sameMx) (BodySite.mk ip2084c3 rfl sameMx)
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  change (if condHolds 4 (cmpSpec (memLoad x.ram 0x20d4d0 32) 0) then
    (0x208298 : Addr) else 0x2084c9) = _
  simp only [Direct.ProcessRun.cap_zero,beq_iff_eq]

theorem raw_allowed (call : Caller i ret x) (nr : number x = 34 ∨ number x = 35)
    (allow : Permitted i x) : Begins 33 x (SlotModel.SysTransition.Handler x (number x).toNat ret) := by
  obtain ⟨rfl,current,state,net⟩ := allow
  have pass := check_cap call nr current state
  rw [ite_eq_right net] at pass
  apply Begins.bind (k := 5) pass
  rintro y ⟨h,_⟩
  apply AvoidCert.bind (k := 4) (reload_service call h)
  intro z hz
  apply AvoidCert.bind (k := 2) (Selected.travel hz (raw_branch _ nr))
  intro u hu
  refine call_handler call hu.toArgs ?_ ?_ hu.pc
  · intro mmapNr
    rw [mmapNr] at nr
    exact absurd nr (by decide)
  · rcases nr with eq|eq <;> rw [eq] <;> decide

variable [Kernel.Proofs.NetworkConfig]

theorem raw_service (call : Caller i ret x) (roles : Roles s j)
    (entered : Transport.entered pin s j i) (svc : Transport.service lm s j)
    (ready : field (s j) i lm.procStateOff = 1)
    (current : ramReadU32 (s j).cpu.external lm.currentSlotAddr = i.val.toUInt32)
    (fr : Frame GuardBytes (s j).cpu.external x.ram)
    (raw : regRax (s j).cpu = 34 ∨ regRax (s j).cpu = 35)
    (savedNr : number x = regRax (s j).cpu)
    (first : saved x 0x248 = regRdi (s j).cpu) (second : saved x 0x250 = regRsi (s j).cpu) :
    Begins 33 x (fun y => SlotModel.SysTransition.Handler x (regRax (s j).cpu).toNat ret y ∧
      y.regs[7] = 0x20d210 ∧ y.regs[6] = regRdi (s j).cpu ∧ y.regs[2] = regRsi (s j).cpu) := by
  have ok := (permitted_iff roles entered ready current fr).mpr svc
  refine (raw_allowed call (savedNr.symm ▸ raw) ok).weaken ?_
  intro y out
  have args := out.args 0
  rw [savedNr] at out
  exact ⟨out,(out.keep 7 (by decide) (by decide)).trans
    (call.proc.trans ((proc_zero i).mpr ok.1)),args.2.1.trans first,args.2.2.1.trans second⟩

end Kernel.Proofs.Direct.CopyGuard.Dispatch
