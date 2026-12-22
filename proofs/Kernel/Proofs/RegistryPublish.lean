import Kernel.Proofs.RegistryLaunch
import Kernel.Proofs.RegistryOnline
import Kernel.Proofs.EgressRunRegisterKernel
import Kernel.Proofs.SlotModelPlan
import Kernel.Proofs.MacLogState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable Direct Direct.Schedule.UserReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a c : PlatformState} {k i j : Nat} {o : StepObs} {t : BusCpu} {P : Check}
  {x y z : View} {ip sp fl ret : Addr} {s : Fin 16} {m n : Ram}

theorem slot_online (h : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i online)
    (state : traceWith e sig b i = a) (cov : CoveredPrefix e sig b i)
    (ready : SlotModel.Ready w e a) (path : Span e sig (SlotModel.KernelChecked w e sig) i a j c)
    (flag : sameFlag a.cpu.external c.cpu.external) :
    Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) j online :=
  online_through h state cov ready.dma path
    (fun _ _ _ _ checked => ⟨checked.live.quiet.2.2,.kernel checked⟩) flag

omit [Kernel.Proofs.NetworkConfig] in
theorem sameFlag.frame (f : Frame (Window 0x62a9d8 4) m n) : sameFlag m n := by
  apply MacLog.flag_frame
  intro i
  apply f
  change Window 0x62a9d8 4 (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 i.val)
  unfold Window
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

theorem online_iret (h : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) k online)
    (ready : SlotModel.Ready w e a) (state : traceWith e sig b k = a)
    (step : BusStep e (raiseSignal (sig k) a) (leave (input e (raiseSignal (sig k) a)) ip sp fl)) :
    Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) (k+1) online := by
  subst a
  obtain ⟨next,out,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) step.retire
  apply h.step rfl next out ready.world ready.dma ready.bar ready.precise.ready.events
  · change Frame _ _ (raiseSignal (sig k) (traceWith e sig b k)).cpu.external
    rw [(raised_fields _ _).2.2.2.2.1]
    exact Frame.refl _
  · exact congrArg (fun m => ramReadU32 m KernelLinkMap.pinned.nicOnlineFlag)
      (raised_fields (sig k) (traceWith e sig b k)).2.2.2.2.1

theorem ServiceInput.publish (h : ServiceInput a.cpu.external)
    (ready : SlotModel.Ready w e a) (he : EnvValid c6iMetalLayout e)
    (state : traceWith e sig b k = a) (clear : ¬ Resume.Pending (raiseSignal (sig k) a))
    (pc : a.cpu.RIP = 0x2071c6) (atRet : AtReturn (input e a) ip sp fl)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (current : memLoad a.cpu.external 0x20d1f0 32 = 0)
    (pre : Console.PreUser (traceWith e sig b) k)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) k online)
    (pages : KeyPages w online a.cpu.external) :
    let run := traceWith e sig b
    Launch run (k+1) ∧ PublishedStatus run (obsWith e sig b) (k+1) online ∧
      KeyPages w online (run (k+1)).cpu.external := by
  obtain ⟨launch,_,keep⟩ := h.launch ready he state clear pc atRet root current pre
  have r := ready.raise (sig k)
  have rip := (raised_fields (sig k) a).2.2.2.2.2.1.trans pc
  letI : Bindings := bindAt e (raiseSignal (sig k) a)
  have step : BusStep e (raiseSignal (sig k) a)
      (leave (input e (raiseSignal (sig k) a)) ip sp fl) :=
    iret_step (r.cpuInput clear) rip (raised_return ready atRet _)
      (InterruptBuffer.ordered he (raiseSignal (sig k) a).tsc)
  exact ⟨launch,(online_iret status ready state step).published,keep online pages⟩

end Kernel.Proofs.Registry
