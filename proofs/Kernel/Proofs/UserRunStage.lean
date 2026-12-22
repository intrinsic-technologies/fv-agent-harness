import Kernel.Proofs.UserRunIngress
import Kernel.Proofs.UserRunNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution RunSecurity RunIngress
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {I : Invariant} {J : Strengthening} {w : InitialWorld} {e : PlatformEnv}
  {rx : Rx} {sig : SignalSchedule} {k : Nat} {b x y a : PlatformState}
  {i : Fin 16} {t u : BusCpu}

def NmiEntry (i : Fin 16) (e : PlatformEnv) (a : PlatformState) (t : BusCpu) : Prop :=
  t = RunNmi.enter (input e a) ∧
  ∀ st m, SameBacking m a.cpu.external → Frame (RunNmi.Visible i) a.cpu.external m →
    UserInstr.Alternate e a st m (RunNmi.enter (UserInstr.swap (input e a) st m))

omit [Kernel.Proofs.NetworkConfig] in
theorem NmiEntry.agree (h : NmiEntry i e x t) (inp : IngressInput i x y)
    (right : BusStep (withRx e rx) y u) :
    Frame (NmiFrameBytes awsInterruptProfile) t.external.ram u.external.ram := by
  have step : BusStep e (replaceRam x y.cpu.external)
      (RunNmi.enter (UserInstr.swap (input e x) (e.uartStatus x.stepNum) y.cpu.external)) :=
    h.2 (e.uartStatus x.stepNum) y.cpu.external inp.view.1 (nmi_frame inp.view)
  have replay := inp.next step rx
  rw [h.1,← bus_unique replay right,RunNmi.enter_bus,nmi_alternate_bus]
  let bus : Uart.Bus := ⟨y.cpu.external,e.uartStatus x.stepNum,[],[]⟩
  have agree := (InterruptFrame.saved x.cpu (input e x).external).agree
    (InterruptFrame.saved x.cpu bus)
  exact fun p hp => (agree p hp).symm

theorem stage_ist (ctx : Context I (Stage J) w e rx sig b k x y) (user : x.cpu.CPL = 3)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (kind : t.Event_Blocked.NMI_BLOCKED = false ∨ NmiEntry i e (raiseSignal (sig k) x) t) :
    t.Event_Blocked.NMI_BLOCKED = false ∨
      Frame (NmiFrameBytes awsInterruptProfile) t.external.ram u.external.ram :=
  kind.imp_right fun delivery =>
    delivery.agree (ingress_input i ctx.pair user ctx.pair.extra.backing) right

omit [Kernel.Proofs.NetworkConfig] in
theorem NmiEntry.private_backed (h : NmiEntry i e a t) (back : PrivateBacked a.cpu.external) :
    PrivateBacked t.external.ram := by
  rw [h.1,RunNmi.enter_bus]
  exact back.pushed a.cpu (e.uartStatus a.stepNum)

end Kernel.Proofs.Direct.UserRun
