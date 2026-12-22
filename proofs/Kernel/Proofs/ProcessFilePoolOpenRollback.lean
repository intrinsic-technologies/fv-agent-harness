import Kernel.Proofs.ProcessFilePoolOpenUndo
import Kernel.Proofs.ProcessFilePoolRemoveWalk
import Kernel.Proofs.ProcessOutRemoveSurvive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.Open
open Registry.PC.Avoid (OtherCert)
open NetRun.DenialVisit (Widen)
open SlotModel.FsRecovery.Close (ReleaseAll)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k n i words : Nat} {x : View} {rs : Direct.ProcessRun.Regs}
  {P : Addr → Prop} {Q : View → Prop} {S : Resume.Post}

theorem rollbackPlan (put : InodePutIntact) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) (before : Saved rs x.ram) (full : Mode.choice x = none) :
    ∃ cost, Returned e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ y, Mode.Failed rs x words i y ∧ Matches y (view c)) := by
  have start := Mode.Pool.allocate
    hi pc sp bp ino
  rw [full] at start
  refine Pool.maskStep (b := b) handler rd kc mt start (by rintro _ _ ⟨_,eq,_⟩; cases eq) ?_
  rintro l c y s h rel
  apply Pool.attach s
  have next : y.pc = 0x203ece := h.pc
  have state : y.regs[13].setWidth 32 ≠ 0 := by rw [h.created]; exact made
  refine Pool.followNext (b := b) handler s.ready s.kernel rel
    (Rollback.ForPool.prepare hi next h.sp h.base h.ino state) (by
      rintro q ((old | data) | pass)
      · exact Registry.PC.Journal.kept_input old
      · exact data.input
      exact pass.input)
    (fun _ hp => Bytes.widen _ (Bytes.subset _ hp))
    (fun _ h => .inl (.inl (.inr h.headers.files))) (by
      rintro _ _ _ _ u _ q ⟨lo,up⟩
      exact .inl (.inr ⟨u.val,u.isLt,.inl ⟨lo,by omega⟩⟩)) ?_
  rintro l1 c1 v s1 g rel1
  apply Pool.attach s1
  have inv' : RamfsInv words v.ram := by rw [g.ram]; exact Rollback.entry_inv hi (h.inv hi inv)
  have ret : memLoad v.ram 0x123fec8 64 = 0x203eea := by rw [g.ram,Rollback.entry,pushed_ret]
  have run := put hi hw inv' Ofile.stack (by decide) g.pc g.sp g.arg ret
  refine Pool.followNext (b := b) handler s1.ready s1.kernel rel1 run PutKeptIntact.input
    (fun p hp => .inl (.inl (.inl (SysOpen.widen_kept p hp))))
    (fun _ h => .inl (.inl (.inl (.inl (.inr h.headers.files))))) (by
      rintro z c' ⟨_,ram'⟩ matchZ u live q ⟨lo,up⟩
      have pos := SlotModel.FsRun.Paths.Remove.presentView matchZ u live
      rw [ram',ProcessFiles.generation_read] at pos
      refine PutKeptIntact.surviving (bp := v.regs[5]) hi u.isLt Ofile.stack ?_ q ⟨lo,by omega⟩
      exact pos.imp (fun root => congrArg Fin.val root) Or.inl) ?_
  rintro l2 c2 v' s2 ⟨out,ram⟩ rel2
  apply Pool.attach s2
  rw [g.ram,g.bp] at ram
  have back := TruncJournal.Checked.SlotModel.FsRun.Open.Rollback.back g out ram
  refine Pool.journalStep (b := b) handler s2.ready s2.kernel rel2 back ?_
  rintro l3 c3 u' s3 post rel3
  apply Pool.attach s3
  have restore := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore
    post.pc post.sp (post.saved hi (h.saved hi before))
  refine Pool.journalStep (b := b) handler s3.ready s3.kernel rel3 restore ?_
  rintro l4 c4 z s4 result rel4
  exact ⟨0,Returned.here ⟨s4,z,⟨y,u',h,post,result⟩,rel4⟩⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
