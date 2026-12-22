import Kernel.Proofs.SysTransitionTokenOrigin
import Kernel.Proofs.UserCopyDispatchNetwork
import Kernel.Proofs.UserCopyDispatchOrigin

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
open Direct.LoaderBoundary (AvoidCert)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

copy_dispatch routeReadApiToken
copy_dispatch service_branch
copy_dispatch service_input
copy_dispatch Handler.service_input

variable {s : TraceStates} {j : Nat} {i : Fin 16} {x y : View} {ret ip : Addr}

theorem tokenSelect (call : Caller i ret x) (nr : number x = 36) :
    Begins 19 x (Selected 0x20848e x) := by
  apply select (cost := 10) call
  · rw [nr]; decide
  · rw [nr]; exact routeReadApiToken

theorem tokenCurrent (call : Caller 0 ret x) (nr : number x = 36) :
    Begins 24 x (Guarded (if memLoad x.ram 0x20d1f0 32 = 0 then 0x2084af else 0x208298) x) := by
  apply Begins.bind (k := 5) (tokenSelect call nr)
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

theorem tokenState (call : Caller 0 ret x) (nr : number x = 36)
    (current : memLoad x.ram 0x20d1f0 32 = 0) :
    Begins 26 x (Guarded (if memLoad x.ram 0x20d4c0 32 = 1 then 0x2084bc else 0x208298) x) := by
  have prev := tokenCurrent call nr
  rw [ite_eq_left current] at prev
  apply Begins.bind (k := 2) prev
  intro z hz
  refine gate_step (fall := 0x2084bc) (address := 0x20d4c0) call hz (BodySite.mk ip2084af rfl sameMx) (BodySite.mk ip2084b6 rfl sameMx)
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  rw [neq_branch]
  change (if !(memLoad x.ram 0x20d4c0 32 == 1) then (0x208298 : Addr) else 0x2084bc) = _
  simp

theorem tokenCap (call : Caller 0 ret x) (nr : number x = 36)
    (current : memLoad x.ram 0x20d1f0 32 = 0) (state : memLoad x.ram 0x20d4c0 32 = 1) :
    Begins 28 x (Guarded (if memLoad x.ram 0x20d4d0 32 = 0 then 0x208298 else 0x2084c9) x) := by
  have prev := tokenState call nr current
  rw [ite_eq_left state] at prev
  apply Begins.bind (k := 2) prev
  intro z hz
  refine gate_step (fall := 0x2084c9) (address := 0x20d4d0) call hz (BodySite.mk ip2084bc rfl sameMx) (BodySite.mk ip2084c3 rfl sameMx)
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  change (if condHolds 4 (cmpSpec (memLoad x.ram 0x20d4d0 32) 0) then
    (0x208298 : Addr) else 0x2084c9) = _
  simp only [Direct.ProcessRun.cap_zero,beq_iff_eq]

theorem tokenAllowed (call : Caller i ret x) (nr : number x = 36)
    (allow : Permitted i x) : Begins 33 x (SlotModel.SysTransition.Handler x (number x).toNat ret) := by
  obtain ⟨rfl,current,state,net⟩ := allow
  have pass := tokenCap call nr current state
  rw [ite_eq_right net] at pass
  apply Begins.bind (k := 5) pass
  rintro y ⟨h,_⟩
  apply AvoidCert.bind (k := 4) (reload_service call h)
  intro z hz
  apply AvoidCert.bind (k := 2) (Selected.travel hz (service_branch _ (.inr nr)))
  intro u hu
  refine call_handler call hu.toArgs ?_ ?_ hu.pc
  · intro mmapNr
    rw [mmapNr] at nr
    exact absurd nr (by decide)
  · rw [nr]; decide

theorem tokenBegin [Kernel.Proofs.NetworkConfig] (orig : Origin s j 0 ip x)
    (svc : Transport.service KernelLinkMap.pinned s j) (nr : regRax (s j).cpu = 36)
    (f : Fresh 0 x y) : Begins 35 y (Token.Call x (regRdi (s j).cpu)) := by
  obtain ⟨savedNr,di,_⟩ := f.user _ orig.regs
  have token := savedNr.trans nr
  have ok := (permitted_iff orig.roles orig.entered orig.runnable orig.current
    (orig.guards.trans f.guards)).mpr svc
  have path := tokenAllowed f.toCaller token ok
  rw [token] at path
  change Begins 33 y (SlotModel.SysTransition.Handler y 36 0x200cae) at path
  apply path.bind (k := 2)
  intro u out
  have branch := Handler.service_input out f.toCaller (.inr rfl)
  rw [token,ite_eq_right (by decide : (36 : Addr) ≠ 35)] at branch
  apply branch.weaken
  rintro z ⟨pc,regs,mem⟩
  refine Token.Call.ofHandler f out pc ?_ ?_ regs mem
  · rw [regs,out.keep 7 (by decide) (by decide),f.proc]
    rfl
  · rw [regs]
    exact (out.args 0).2.1.trans di

theorem Tracked.tokenBind {P : Addr → Prop} {n m : Nat} {Q R : View → Prop}
    (h : Tracked i P n x Q) (next : ∀ y, Q y → Tracked i P m y R) : Tracked i P (n+m) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | issue site pc g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site pc g safe fun q => ih q next

theorem tokenCall [Kernel.Proofs.NetworkConfig] (orig : Origin s j i ip x)
    (svc : Transport.service KernelLinkMap.pinned s j) (nr : regRax (s j).cpu = 36) :
    Tracked 0 Driver.Framed.Protected 197 x (Token.Call x (regRdi (s j).cpu)) := by
  have slot : i = 0 := Option.some.inj (orig.entered.2.1.symm.trans svc.2.1)
  subst i
  refine (origin orig).tokenBind (m := 35) ?_
  exact fun _ f => (tokenBegin orig svc nr f).tracked f.toCaller protectedFramed

end Kernel.Proofs.Direct.CopyGuard.Dispatch

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192

theorem ofTokenDispatch {n : Nat} {x : View} {Q : View → Prop}
    (h : Direct.CopyGuard.Dispatch.Tracked 0 Protected n x Q) : Safe.Proof n x Q := by
  induction h with
  | done p => exact .done p
  | issue site pc g safe _ ih => exact .issue site.checked pc g safe ih

theorem tokenCall [Kernel.Proofs.NetworkConfig] {s : TraceStates} {j : Nat} {i : Fin 16}
    {x : View} {ip : Addr} (orig : Origin s j i ip x)
    (svc : Transport.service KernelLinkMap.pinned s j) (nr : regRax (s j).cpu = 36) :
    Safe.Proof 197 x (Token.Call x (regRdi (s j).cpu)) :=
  ofTokenDispatch (Direct.CopyGuard.Dispatch.tokenCall orig svc nr)

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
