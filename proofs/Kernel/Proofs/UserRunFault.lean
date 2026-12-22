import Kernel.Proofs.UserRunRaised
import Kernel.Proofs.UserRunSaved
import Kernel.Proofs.UserFaultDeliver
import Kernel.Proofs.BootContinuationUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {i : Fin 16} {s t u : BusCpu}
  {info : Exception_Info} {lam : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem Thrown.run [inst : Bindings] (h : Thrown i s info t)
    (feat : Prelude.ReportsCPUFeature inst.processor t CPUID_LAM_Encoding lam) :
    X86.Machine.step s = some (.next (faultExit s (UserFault.faultExit t lam info h.vector))) :=
  h.resume _ (UserFault.deliver h.ready h.concurrent info h.vector h.cause feat)

omit [Kernel.Proofs.NetworkConfig] in
theorem Raised.delivery (h : Raised i e a info t) (src : Source i a) :
    ∃ (lam : Bool) (hv : UserFault.Hardware info.vector),
      let v := faultExit (input e a) (UserFault.faultExit t lam info hv)
      Synchronous i e a ∧ BusStep e a v ∧ UserInstr.Controls (input e a) v ∧ SavedCpu v := by
  letI : Bindings := bindAt e a
  obtain ⟨first,again⟩ := h
  obtain ⟨lam,feat⟩ := first.ready.access.machine.env.features t CPUID_LAM_Encoding
  have step := first.run feat
  refine ⟨lam,first.vector,.inr ⟨_,step,first.post_handler lam src.masked,?_⟩,
    step,first.controls_handler lam,
    fault_saved (input e a) (first.selector.trans src.roles.cs) lam info first.vector⟩
  intro st m es view support
  let v := UserInstr.perturb (input e a) st m es
  obtain ⟨u,alt,pair⟩ := again st m es view support
  have other := reportsCPUFeature_of_sameControls (same_controls pair) feat
  exact ⟨_,alt.run other,fault_replay (input e a) v rfl
    (UserFault.fault_replay lam info first.vector pair),alt.post_handler lam src.masked⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fault_mxcsr (s t : BusCpu) (lam : Bool) (info : Exception_Info)
    (hv : UserFault.Hardware info.vector) :
    (faultExit s (UserFault.faultExit t lam info hv)).FXSAVE_MXCSR_Mask = t.FXSAVE_MXCSR_Mask := by
  unfold faultExit
  split <;> rfl

theorem Raised.retired (h : Raised i e (raiseSignal (sig k) c) info t)
    (src : Source i c) (atK : RunSecurity.At I w e sig b k c)
    (before : TrapSource t) (mx : t.FXSAVE_MXCSR_Mask = (raiseSignal (sig k) c).cpu.FXSAVE_MXCSR_Mask) :
    let a := raiseSignal (sig k) c
    ∃ (lam : Bool) (hv : UserFault.Hardware info.vector),
      let v := faultExit (input e a) (UserFault.faultExit t lam info hv)
      let d := (complete e a v).1
      Retired w e sig k c i v ∧ BootPair.ModelReplay w e sig k c ∧ Trap i d ∧ UserSaved d ∧
      d.cpu.Event_Blocked.STI_BLOCKING = t.Event_Blocked.STI_BLOCKING := by
  obtain ⟨lam,hv,sync,step,ctrl,saved⟩ := h.delivery (src.raise (sig k))
  have paired := sync.paired (w := w) atK.boot.1 src.masked
  have r := paired.1.retired step
  exact ⟨lam,hv,r,paired.2,r.trap atK src.slot src.memory ctrl
    ((fault_mxcsr _ t lam info hv).trans mx) (before.trap _ lam info hv),
    r.saved atK saved,fault_sti _ _ _ _ _⟩

end Kernel.Proofs.Direct.UserRun
