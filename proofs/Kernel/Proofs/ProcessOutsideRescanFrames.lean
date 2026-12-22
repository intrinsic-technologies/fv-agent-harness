import Kernel.Proofs.ProcessOutsideRescanLaw
import Kernel.Proofs.ProcessOutExecMeta
import Kernel.Proofs.ProcessOutExecOrphan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
open SlotModel.FaultDispatch.OrphanScan.Physical (Action)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {a b c : PlatformState} {o : StepObs} {irq : Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem positionSpan {P : Check} (path : Span e sig P k a j c)
    (atA : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (fr : ∀ {r x y obs}, P r x y obs → Frame PositionBytes x.cpu.external y.cpu.external) :
    PositionSpan (traceWith e sig b) k j :=
  fun u lo hi => fr ((path.traced atA cov).2.2 u lo hi)

theorem kernelPositions (hw : valid w) (s : ScanLog.KernelTick Return.kept w e sig k a c o) :
    Frame PositionBytes a.cpu.external c.cpu.external := by
  rintro p (tab | pool)
  · exact s.frame p (positionKept tab)
  exact kernelPool hw s.kernel p pool

theorem trapPositions (hw : valid w) (s : ScanLog.TrapTick Return.kept w e sig k a c o) :
    Frame PositionBytes a.cpu.external c.cpu.external := by
  rintro p (tab | pool)
  · exact s.control.1.1.1.2.2 p (positionKept tab)
  exact trapPool hw s.control.1.1.1.1 p pool

theorem cleanPositions (hw : valid w) (edge : Edge e sig k a c o)
    (s : Exec.BeforeMeta (CleanupEvent w e sig) k a c o) :
    Frame PositionBytes a.cpu.external c.cpu.external := by
  have clean := s.1.1.clean (model := a) edge
  have files := clean.tick.files
  rintro p (((metaBytes | fd | ⟨r,file⟩ | ⟨i,pipe⟩) | ofile) | pool)
  · exact s.1.2 p metaBytes
  · exact files p (.inl fd)
  · unfold Window at file
    exact files p (.inr (by omega))
  · unfold Window at pipe
    exact files p (.inr (by omega))
  · exact files p (.inr (by omega))
  apply clean.1.1.outside p
  have outside := ProcessFiles.poolOutside hw pool
  refine ⟨outside.1,?_⟩
  rintro (ws | ist)
  · exact outside.2 ws
  have bound : 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 := pool
  unfold SlotModel.Trap.Ist at ist
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem fieldRead (m : Ram) (i : Fin 16) {offset n : Nat} (v : BitVec n)
    (hi : offset + n/8 ≤ 776) :
    Frame ReadByte m (memStore m (fieldAddr i offset) v) := by
  have := field_nat i (off := offset) (by omega)
  have := i.isLt
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo high
  rcases hp with ((metaBytes | metaBytes) | ⟨r,fd⟩ | ⟨d,file⟩ | ⟨q,pipe⟩) | ofile
  · unfold Window at metaBytes
    omega
  · omega
  · unfold Window at fd
    by_cases r.val < i.val <;> omega
  · unfold Window at file
    omega
  · unfold Window at pipe
    omega
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem actionRead (h : Action e sig k a c irq) :
    Frame ReadByte a.cpu.external c.cpu.external := by
  rcases h with ⟨_,fr⟩ | ⟨d,ok,_,fr⟩
  · exact fr.mono fun _ hp => ReadByte.input hp
  refine Frame.trans ?_ (fr.mono fun _ hp => ReadByte.input hp)
  cases ok with
  | quiet => exact .refl _
  | detach t => exact fieldRead _ t (offset := 696) 0#32 (by decide)
  | release t => exact fieldRead _ t (offset := 688) 0#64 (by decide)
  | status t code => exact fieldRead _ t (offset := 720) code (by decide)
  | zombie t => exact fieldRead _ t (offset := 688) 3#32 (by decide)

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
