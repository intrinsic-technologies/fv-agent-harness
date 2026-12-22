import Kernel.Proofs.RunMacDevice
import Kernel.Proofs.FxStateLive

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {o : StepObs}

theorem field_journal (ds : List Write) (m : Ram) :
    MacLog.Journal m (Save.journal ds) (Save.ram ds m) := by
  induction ds generalizing m with
  | nil => exact .nil _
  | cons d ds ih =>
    have head : MacLog.Journal m d.journal (d.ram m) := by
      cases d with
      | none => exact .nil _
      | store p v => exact .store m p v
    exact head.append (ih (d.ram m))

theorem saved_generated {s t : BusCpu} (post : FxState.Saved s t i) :
    MacLog.Generated s.external t.external := by
  refine ⟨saveJournal s i,?_,?_⟩
  · rw [post.stores,List.reverse_append,List.reverse_reverse]
  · rw [post.ram]
    exact field_journal (Save.writes i s) s.external.ram

theorem save_log (env : EnvValid c6iMetalLayout e)
    (cpu : @Input (bindAt e a) (input e a)) (pc : a.cpu.RIP = 0x2074b0)
    (arg : a.cpu.GPR[7] = slot i) : MacLog.Replays e a := by
  letI : Bindings := bindAt e a
  exact MacLog.Replays.ofGenerated (t₀ := saveResult (input e a) i)
    (save_uniform cpu pc i arg (Save.canonical env a)).1
    (saved_generated (save_post (input e a) i cpu.armed.ready pc))

theorem restore_log (cpu : @Input (bindAt e a) (input e a))
    (pc : a.cpu.RIP = 0x2074c0) (arg : a.cpu.GPR[7] = slot i)
    (image : ValidSlot a.cpu.external i) : MacLog.Replays e a := by
  letI : Bindings := bindAt e a
  obtain ⟨step,_,post,_⟩ := restore_slot cpu pc i arg image
  exact MacLog.Replays.realizes (t₀ := slotResult (input e a) i) step post

variable [Kernel.Proofs.NetworkConfig]

theorem save_safe (r : SaveLive w e sig k b c o i) :
    FlowCert.SafeLog (storesAt e (raiseSignal (sig k) b)) := by
  rw [r.stores]
  intro p v mem
  have bound := saveJournal_dest _ _ mem
  unfold Save.region Window at bound
  rw [slot_nat] at bound
  unfold Window
  omega

theorem save_skip (r : SaveLive w e sig k b c o i) :
    RunMac.Skip (storesAt e (raiseSignal (sig k) b)) :=
  RunMac.Skip.ofWindows (save_safe r)

end Kernel.Proofs.Direct.Schedule
