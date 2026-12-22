import Kernel.Proofs.ProcessFileSparseBlocks
import Kernel.Proofs.ProcessFileSparseSegment
import Kernel.Proofs.ProcessFileBlocksReplies
import Kernel.Proofs.ProcessFilesWriteLeafPlan
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessOutVectorInvariant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh (toEntry writevFreshEntry finishAt writevEndAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem vectorBlocks (lift : ProcessOutside.LiftMoves Moved CheckedBlocks)
    (moves : MovePlan) : ProcessOutside.VectorMoves CheckedBlocks :=
  lift moves (fun fr old => CheckedBlocks.frame old fr)
    (fun old fs move => CheckedBlocks.moved old fs move)

theorem vectorCallRow {P : Ram → Prop} (frame : Regular.ReplyFrame P)
    (vector : ProcessOutside.VectorMoves P)
    (scalar : Regular.ScalarRow P) (blocked : Regular.BlockedRow P) :
    Regular.CallRow P (fun nr => nr = 3) := by
  intro w e sig b j i n ip l ent call nr cov next old
  have lt := next.order
  obtain ⟨k,h,front,le,a,dispatch,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    KeyHandoff.before_user (arrival ent call nr (by decide)) rfl call.covered
      (fun s => s.2.1) lt next.user
  have atK := (front.traced rfl call.covered).2.1
  have lo := front.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ before _ _ => Nat.le.step before)
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (toEntry fresh hd mt)
  obtain ⟨ready,seg,caller,env,fs,_,io,code⟩ :=
    writevFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := vector (C := i ≠ 0) (sig := sig) (j := k)
    call.env caller env (by decide) id ready seg fs io code
  obtain ⟨t,hi,long,ticks,secure,mx,⟨post,cc⟩,keep⟩ :=
    writeSegment path hm (kp.root.trans src.selected.root) rd.world atK cov le next.user
  have reply := finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (writevEndAt kc ticks secure mx post cc)
  have final := keep (frame before old)
  by_cases park : (view (traceWith e sig b t)).regs[0] = KernelObjects.Dispatch.kBlock
  · have three : regRax (traceWith e sig b j).cpu = 3 := BitVec.eq_of_toNat_eq nr
    exact blocked ent call cov next hi reply
      (by rw [three]; unfold Assembly.Slice.RetryNumber; decide) park (by omega) final
  exact scalar ent call cov next hi reply park (by omega) final

theorem writeRowsWithVector (lift : ProcessOutside.LiftMoves Moved CheckedBlocks)
    (moves : MovePlan)
    (scalar : Regular.ScalarRow CheckedBlocks) (blocked : Regular.BlockedRow CheckedBlocks)
    (one : Regular.CallRow CheckedBlocks (fun nr => nr = 1)) : WriteRows :=
  writeRowsOf one (vectorCallRow CheckedBlocks.replyFrame
    (vectorBlocks lift moves) scalar blocked)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
