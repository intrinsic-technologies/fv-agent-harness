import Kernel.Proofs.ProcessLaunch
import Kernel.Proofs.ProcessLaunchFresh
import Kernel.Proofs.ProcessLaunchFlags
import Kernel.Proofs.ProcessLaunchContext
import Kernel.Proofs.ProcessSwitchFresh
import Kernel.Proofs.ProcessSwitchIret

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (FirstStop adminPath)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16} {ip sp : Addr} {y : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem freshOf (r : ProcessSwitch.FreshReturn i ip sp y) (f : ProcessSwitch.FreshFlags y) :
    ProcessView.Fresh y ip sp := by
  obtain ⟨_,_,_,_,ctx,restore,pop,ent⟩ := r
  exact ⟨fresh_rip ent,fresh_flags f,fresh_gpr restore ctx pop ent⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem image_role (r : RoleLoader.Role) : ProcessView.image w r.slot = r.bytes w := by
  cases r <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem role_small (r : RoleLoader.Role) : r.slot.val < 3 := by
  cases r <;> decide

theorem firstWaiting (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (Checked.Execution.traceWith e sig b) k)
    (role : RoleLoader.Role) (ne : role.slot.val ≠ 0) :
    ProcessSwitch.WaitingFresh role.slot (bump (Elf.elfEntry (role.bytes w))) 0x103feffc0
      (Checked.Execution.traceWith e sig b k) (Checked.Execution.traceWith e sig b k) := by
  have src := installedAtFirst hb (adminPath hb sig) first
  have state := src.2.1.2.first.topology.2.2.1 role.slot
  rw [ite_eq_left (role_small role)] at state
  refine ⟨firstContext hb first role ne,?_,Frame.refl _⟩
  change memLoad _ (ProcessRun.fieldAddr role.slot 688) 32 = 1
  rw [ProcessRun.field_load _ role.slot (off := 688) (by decide)]
  exact congrArg UInt32.toBitVec state.2

theorem firstTrace (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (Checked.Execution.traceWith e sig b) k) :
    ∃ up i a, Registry.FirstTrace w e sig b up i a (bump (Elf.elfEntry w.elfService)) 0x103feffc0
      k (Checked.Execution.traceWith e sig b k) := by
  obtain ⟨⟨_,_,_,install⟩,_⟩ := installedAtFirst hb (adminPath hb sig) first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := install
  obtain ⟨i,a,_,_,_,_,_,trace⟩ := launch.via
  exact ⟨_,i,a,trace⟩

theorem firstFresh (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (Checked.Execution.traceWith e sig b) k) :
    ProcessView.Fresh (Checked.Execution.traceWith e sig b k)
      (bump (Elf.elfEntry w.elfService)) 0x103feffc0 := by
  obtain ⟨_,_,_,trace⟩ := firstTrace hb first
  refine freshOf trace.regs ?_
  obtain ⟨j,a,eq,_,site,next⟩ := trace.result.issue
  refine ⟨_,site.ready.vm,?_⟩
  rw [next]
  rfl

end Kernel.Proofs.Direct.ProcessLaunch
