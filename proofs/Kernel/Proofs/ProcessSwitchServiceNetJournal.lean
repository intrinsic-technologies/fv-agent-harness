import Kernel.Proofs.ProcessSwitchServiceNetFrame
import Kernel.Proofs.NanoTimeJournal

namespace Kernel.Proofs.Direct.ProcessSwitch.ServiceNet
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open SlotModel.HighCert (Origin KernelTrace TrapSecure)
open SlotModel.NanoTime.Sys.ClockRow (PhysTickS)
open SlotModel.SysTransition (CodeCheck WithRx TameKcS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {p : Addr} {o : StepObs}
  {D : Addr → Prop} {J K : Addr → UInt8 → Prop}

theorem address {m n : Ram} {va : Nat} (tree : UserState.Tree n 0)
    (fr : Frame BootPT.area m n) (hit : userByteAddress n 0 va true p) :
    userByteAddress m 0 va true p := by
  have tables : Frame (c6iMetalLayout.slotTables 0).contains n m :=
    fun q hq => (fr q (UserState.PageReads.slot hq).1).symm
  have walk : walkUserVa m (c6iMetalLayout.slotPml4 0) va =
      walkUserVa n (c6iMetalLayout.slotPml4 0) va := tree.holds.walk_frame tables _ _ _ _
  unfold userByteAddress
  rw [walk]
  exact hit

private theorem site {y : View} {ip : Addr} {op : Form}
    (widen : ∀ p v, J p v → K p v) (h : Origin D J y ip op) : Origin D K y ip op := by
  cases h with
  | direct atPc => exact .direct atPc
  | memory atPc log => exact .memory atPc fun t q v mem away => widen q v (log t q v mem away)
  | dma atPc log => exact .dma atPc fun t q v mem away => widen q v (log t q v mem away)

variable [Kernel.Proofs.NetworkConfig]

private theorem kernel (widen : ∀ p v, J p v → K p v)
    (h : KernelTrace D J w e sig k a c o) : KernelTrace D K w e sig k a c o := by
  cases h with
  | pause step => exact .pause step
  | issue step =>
    obtain ⟨t,u,r⟩ := step.bus
    exact .issue ⟨step.ready,step.segments,step.clear,site widen step.site,step.ip,step.same,
      step.guard,t,⟨u.uniform,u.allowed,fun q v mem away => widen q v (u.recorded q v mem away),
      u.raw⟩,r⟩

private theorem trap (widen : ∀ p v, J p v → K p v)
    (h : TrapSecure D J w e sig k a c o) : TrapSecure D K w e sig k a c o := by
  cases h with
  | pause step => exact .pause step
  | issue step live =>
    obtain ⟨t,u,r⟩ := step.bus
    exact .issue ⟨step.ready,step.clear,site widen step.site,step.ip,step.same,step.guard,t,
      ⟨u.uniform,u.allowed,fun q v mem away => widen q v (u.recorded q v mem away),u.raw⟩,r⟩ live

theorem clockTick (hw : valid w) (reg : (c6iMetalLayout.slotRange 0).contains p)
    (wide : ∀ q v, J q v → SlotModel.UserCopy.Bulk.slotStores true 0 q v)
    (avoid : ∀ z, ¬ J p z)
    (h : PhysTickS ((0 : Fin 16) ≠ 0) J w e sig k a c o) :
    PhysTickS ((0 : Fin 16) ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true 0) w e sig k a c o ∧
    peek c.cpu.external p = peek a.cpu.external p :=
  ⟨⟨⟨⟨kernel wide h.1.1.1,h.1.1.2.1,fun ne => (ne rfl).elim⟩,h.1.2⟩,h.2⟩,
    secureByte hw (NetRun.DenialVisit.ClockCall.Tick.secure h.plain) reg avoid⟩

theorem randomTick (hw : valid w) (reg : (c6iMetalLayout.slotRange 0).contains p)
    (wide : ∀ q v, J q v → SlotModel.RandomRun.UserWrite 0 q v)
    (avoid : ∀ z, ¬ J p z)
    (h : CodeCheck (fun _ => False) J w e sig
      (WithRx (TameKcS ((0 : Fin 16) ≠ 0) SlotModel.StackCopy.PhysKeep (fun _ => False)
        J w e sig)) k a c o) :
    SlotModel.RandomRow.RandomTick 0 w e sig k a c o ∧
    peek c.cpu.external p = peek a.cpu.external p := by
  have step := (CodeCheck.control h).1
  refine ⟨⟨⟨⟨trap wide step,h.1.1.2⟩,⟨h.1.2.1.1,fun ne => (ne rfl).elim⟩,h.1.2.2⟩,h.2⟩,?_⟩
  have off : SlotModel.SysTransition.StoresAvoid (fun q => q = p) e sig k a := by
    intro q z mem eq
    subst q
    have safe := SlotModel.NanoTime.slot_outside hw 0 p reg
    exact avoid z (step.journal mem safe.2 safe.1.1)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays off
  refine (fr.trans (device_frame_on step.edge ret step.dma
    (SlotModel.SysTransition.trap_bar step) ?_)) p rfl
  rintro q rfl hit
  exact RunSecurity.nic_outside_slot hw hit 0 reg

end Kernel.Proofs.Direct.ProcessSwitch.ServiceNet
