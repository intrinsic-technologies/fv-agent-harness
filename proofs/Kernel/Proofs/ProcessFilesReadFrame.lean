import Kernel.Proofs.ProcessFilesReadResult
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessFilesScalarInput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysRead (Post stable outside fresh_stack)
open SlotModel.ProcessRun.ExecPre (pool_stable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t num : Nat} {ip : Addr} {x z : View}

theorem Arrived.pool (arr : Arrived w e sig b j i ip num t c) :
    Frame c6iMetalLayout.ramfsPool.contains
      (traceWith e sig b (j+1)).cpu.external c.cpu.external := by
  obtain ⟨_,a,pre,_,hist,rd,_⟩ := arr
  apply (poolSpan rd.world pre).trans
  exact hist.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains a.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ tick =>
      prev.trans ((SlotModel.ClockRow.checkedOutside tick.1.kernel).mono fun _ hp => poolOutside rd.world hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem readPreserved (post : Post i 0x123fee0 0x200cae x z) :
    Frame FsRun.Metadata x.ram z.ram ∧ Frame c6iMetalLayout.ramfsPool.contains x.ram z.ram := by
  have off (q : Addr) (hq : c6iMetalLayout.ramfsPool.contains q) :
      outside 0x123fee0 i q := by
    have bound : 0x100000000 ≤ q.toNat ∧ q.toNat < 47 * 2^30 := hq
    constructor
    · unfold stable Window
      simp only [BitVec.reduceToNat]
      omega
    · intro slot
      have := (c6iMetalLayout_slotBounds i).1
      have := slot.1
      omega
  cases post.effect with
  | stopped r =>
    exact ⟨(r.records fresh_stack).mono fun _ h => FsRun.TableBytes.records (.inl h),
      r.frame.mono fun q h => (off q h).1⟩
  | @regular o _ _ _ r =>
    refine ⟨(r.fields fresh_stack).mono fun _ h => .inl h,r.frame.mono ?_⟩
    intro q h
    have lo : 0x100000000 ≤ q.toNat := h.1
    have base := FsRecovery.reference_nat o.isLt
    have field : (Transport.openFileAddr KernelLinkMap.pinned o.val + 16).toNat =
        (Transport.openFileAddr KernelLinkMap.pinned o.val).toNat + 16 := addr_sum _ 16 (by omega)
    exact ⟨off q h,by unfold Window; omega⟩
  | @pipe _ p _ _ _ _ r =>
    refine ⟨r.metadata fresh_stack,r.frame.mono ?_⟩
    intro q h
    have lo : 0x100000000 ≤ q.toNat := h.1
    have := PrepCopy.Pipe.head_nat p
    exact ⟨off q h,by unfold Window; omega⟩

theorem ReadAt.preserved (ans : ReadAt w e sig b j i ip t c)
    (hw : valid w) (initial : Frame c6iMetalLayout.ramfsPool.contains
      (traceWith e sig b j).cpu.external (traceWith e sig b (j+1)).cpu.external) :
    Frame FsRun.Metadata (traceWith e sig b j).cpu.external c.cpu.external ∧
      Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,arr,_,_,_,_,_,_,_,_,post,mt,fr⟩ := ans
  obtain ⟨head,pool⟩ := readPreserved post
  exact ⟨(arr.scalar.tables.mono fun _ hp => .inl hp).trans
    (head.trans (mt.direct.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))),
    initial.trans (arr.pool.trans (pool.trans (fr.mono fun _ hp => pool_stable hw hp)))⟩

end Kernel.Proofs.Direct.ProcessFiles
