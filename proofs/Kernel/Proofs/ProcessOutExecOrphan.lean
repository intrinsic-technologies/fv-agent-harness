import Kernel.Proofs.ProcessOutExecCleanup
import Kernel.Proofs.ProcessFilesClosePhysical
import Kernel.Proofs.RunGuardPhysicalOccupiedPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (fieldAddr field_nat)
open Direct.UserMap (cr3Addr)
open SlotModel.FaultDispatch (ExitStack CleanupStep cleanupCost)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick Tick)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
open SlotModel.FaultDispatch.OrphanScan.Physical (Action)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {a b c : PlatformState} {i : Fin 16} {ad ret : Addr} {irq : Prop}

theorem orphanTrace (cleanup : Cleanup) (h : SlotModel.ReleaseVisit w e sig i i ad ret k b j c)
    (he : EnvValid c6iMetalLayout e) (ha : ExitStack ad) (old : UserState.Image b.cpu.external)
    (field : memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (WithInodes (CleanupEvent w e sig)) (cleanupCost b.cpu.external i i) j c
      (fun l d => Span e sig (CleanupStep w e sig) k b l d ∧ Span e sig (Tick w e sig) j c l d ∧
        j + cleanupCost b.cpu.external i i ≤ l ∧ SlotModel.ProcessRun.OrphanEntry w e i ad ret b d) := by
  have plan := cleanup (k := j) (sig := sig) he h.entry.selected
    h.entry.pc h.entry.sp ha h.entry.regs.proc h.entry.regs.idx h.entry.paging h.current (fun _ => field)
  apply (plan.recount h.entry.cost).history.weaken
  rintro l d ⟨path,len,out⟩
  have reset := path.map (Q := CleanupStep w e sig) fun _ _ _ _ edge tick =>
    (tick.1.clean (model := b) edge).1.1
  exact ⟨h.steps.trans reset,path.map
    (fun _ _ _ _ edge tick => CleanTick.tick (tick.1.clean (model := b) edge)),
    len,h.entry.active ha old h.steps reset out⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem fieldInodes (m : Ram) (i : Fin 16) {offset n : Nat} (v : BitVec n)
    (hi : offset + n/8 ≤ 912) :
    Frame (Window 0x222ae0 0x206800) m (memStore m (fieldAddr i offset) v) := by
  have := field_nat i (off := offset) (by omega)
  have := i.isLt
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo high
  unfold Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem actionInodes (h : Action e sig k a c irq) :
    Frame (Window 0x222ae0 0x206800) a.cpu.external c.cpu.external := by
  rcases h with ⟨_,fr⟩ | ⟨d,ok,_,fr⟩
  · exact fr.mono fun _ hp => ProcessFiles.inodeInput hp
  refine Frame.trans ?_ (fr.mono fun _ hp => ProcessFiles.inodeInput hp)
  cases ok with
  | quiet => exact .refl _
  | detach t => exact fieldInodes _ t (offset := 696) 0#32 (by decide)
  | release t => exact fieldInodes _ t (offset := 688) 0#64 (by decide)
  | status t code => exact fieldInodes _ t (offset := 720) code (by decide)
  | zombie t => exact fieldInodes _ t (offset := 688) 3#32 (by decide)

end Kernel.Proofs.Direct.ProcessOutside.Exec
