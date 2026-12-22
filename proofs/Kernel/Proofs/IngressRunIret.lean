import Kernel.Proofs.IngressRunSwitch
import Kernel.Proofs.ScheduleRunIretLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z a : PlatformState} {k : Nat} {I : Invariant}
  {t u : BusCpu} {o : StepObs} {ip sp fl value : Addr} {gs : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem basePublic (cpu : @Schedule.Input (bindAt e a) (input e a))
    (vmx : a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (site : Schedule.BaseAt a gs value) :
    PublicIssue e a (Schedule.afterBase gs value (input e a)) := by
  intro m status agree
  letI : Bindings := bindAt e a
  let v : Uart.Bus := ⟨m,status,[],[]⟩
  have frame : Frame Support a.cpu.external m := fun p hp => agree p (support_public p hp)
  have alt := SlotModel.CpuInput.alternate cpu v frame
  refine ⟨_,Schedule.base_step (sb := e.staticBindings) (tsc := a.tsc) alt
    site.site vmx site.index site.data site.low,?_⟩
  cases gs <;> exact ⟨⟨rfl,rfl,fun p hp => (agree p hp).symm⟩,fun _ _ => rfl,rfl⟩

theorem Context.baseEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (ctl : Schedule.Control w e sig k x z o)
    (site : Schedule.BaseAt x gs value)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  let a := raiseSignal (sig k) x
  letI : Bindings := bindAt e a
  have h := ctl.ready.raise (sig k)
  have cpu := h.cpuInput ctl.clear
  have mt : Matches (view x) (view a) := by
    rw [show view a = view x from view_raise _ _]
    exact .refl _
  have actual := site.transfer mt
  refine ctx.publicEffects pre (actual.uniform cpu h.vmx).1
    (basePublic cpu h.vmx actual) ?_ ?_ left right
  · cases gs <;> exact h.free
  · cases gs <;> exact .refl _

omit [Kernel.Proofs.NetworkConfig] in
theorem descriptorPublic {p : Addr} (hp : Descriptors.Area p) : ¬ Excluded p := by
  intro hit
  unfold Descriptors.Area at hp
  rcases UserRun.excluded_cases hit with dma | nmi
  · change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at dma
    omega
  · rw [InterruptFrame.inside] at nmi
    omega

open Schedule.UserReturn in
theorem iretPublic (h : AtIret w e a ip sp fl) :
    PublicIssue e a (result e a ip sp fl) := by
  intro m status agree
  letI : Bindings := bindAt e a
  let v : Uart.Bus := ⟨m,status,[],[]⟩
  let s := input e a
  have frame : Frame Support a.cpu.external m := fun p hp => agree p (support_public p hp)
  have alt := SlotModel.CpuInput.alternate (h.ready.cpuInput h.clear) v frame
  have desc : Frame Descriptors.Area a.cpu.external m := fun p hp => agree p (descriptorPublic hp)
  have r := h.ret
  have restore : AtReturn {s with external := v} ip sp fl :=
    ⟨r.stack.frame (frame.mono fun _ hp => .inr (.inr hp)),r.sp,r.low,
      r.tables.transfer rfl desc,r.cs,r.ss,
      ⟨r.data.ds,r.data.es,r.data.fs,r.data.gs,r.data.fsBase,r.data.gsBase⟩,r.vmx,r.nt⟩
  exact ⟨_,retire alt h.pc restore h.order,
    ⟨rfl,rfl,fun p hp => (agree p hp).symm⟩,fun _ _ => rfl,rfl⟩

theorem Context.iretEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (h : Schedule.UserReturn.AtIret w e (raiseSignal (sig k) x) ip sp fl)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u :=
  ctx.publicEffects pre h.bus (iretPublic h) rfl (.refl _) left right

end Kernel.Proofs.Direct.RunIngress
