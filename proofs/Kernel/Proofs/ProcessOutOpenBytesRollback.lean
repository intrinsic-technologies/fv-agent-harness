import Kernel.Proofs.ProcessOutOpenBytesSuccess
import Kernel.Proofs.ProcessOutRemoveSurvive

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback.ForBytes
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes (Release area guardStore Data dataOther)
open NetRun.DenialVisit (LeafCert)
open Registry.PC.Avoid (OtherCert markOther)
open Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open Direct.FsRecovery.Inode (links_ea)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {x y : View} {i : Nat}

theorem test (pc : x.pc = 0x203ece) :
    LeafCert Release 2 x
      (Route.Same x (if x.regs[13].setWidth 32 = 0 then 0x203efe else 0x203ed3)) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip203ece rfl unchanged rfl) with [Direct.PrepMap.test32X]
  refine AvoidCert.jcc (markOther _ _ ip203ed1 rfl unchanged rfl)
    0x203efe 0x203ed3 (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  exact .done ⟨Direct.FsRecovery.Inode.branch32 _ _ _ _,rfl,rfl⟩

theorem call (hi : i < 256) (pc : x.pc = 0x203ed3) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    LeafCert Release 4 x (Called x i) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip203ed3 rfl unchanged rfl) with [base,links_ea]
  · exact (FsRecovery.Inode.inode hi).sub 28 4 (by decide)
  · have bounds := inodeAddr_bounds hi
    have addr : (inodeAddr i + 28#64).toNat = (inodeAddr i).toNat + 28 :=
      fieldAddr_toNat hi (c := 28) (by decide)
    refine guardStore (a := inodeAddr i + 28#64)
      (Ofile.Lift.widenAvoid (Paths.inodeWrite (off := 28) hi (by decide)))
      (by omega) ?_
    rintro q win ⟨j,hj,hq⟩
    by_cases eq : j = i
    · subst j
      unfold Data Window at hq
      unfold Window at win
      omega
    exact (dataOther hj hi eq hq).2.1 (by unfold Window at win ⊢; omega)
  jstep (markOther _ _ ip203edf rfl unchanged rfl) with [Direct.PrepCert.Form.move32X]
  jstep (markOther _ _ ip203ee2 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ ip203ee5 rfl unchanged rfl) 0x2032e0 0x203eea
    (by decide) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · direct_normalize
    simp only [sp]
    exact SysOpen.avoidStack area _ (by decide) (by decide) _
  direct_normalize
  apply AvoidCert.done
  simp only [sp]
  exact ⟨rfl,by simp,by simp,by simp,by simpa using ino,rfl⟩

theorem prepare (hi : i < 256) (pc : x.pc = 0x203ece) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) : LeafCert Release 6 x (Called x i) := by
  refine (test pc).bind (k := 4) ?_
  rintro a ⟨ip,regs,ram⟩
  rw [ite_eq_right made] at ip
  apply (ForBytes.call hi ip (by rw [regs,sp]) (by rw [regs,base]) (by rw [regs,ino])).weaken
  intro b h
  exact ⟨h.pc,h.sp,by rw [h.bp,regs],by rw [h.bx,regs],h.arg,by rw [h.ram,ram]⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback.ForBytes

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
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

variable [Kernel.Proofs.NetworkConfig]

theorem nextFrame (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a)) (cert : OtherCert P n x Q)
    (inp : ∀ q, P q → Inputs q) (sub : ∀ q, Widen ReleaseAll q → P q)
    (safe : ∀ {y}, Q y → ∀ j, j < 256 → inoSize y.ram j ≠ 0 → ∀ q, Data j q → P q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ cost, Tracked e sig Step cost l c S) :
    ∃ cost, Tracked e sig Step cost k a S := by
  have path := Bytes.follow (k := k) (b := b) handler rd kc mt cert inp sub safe
  obtain ⟨cost,total⟩ := Tracked.bindVariable path (S := S) (by
    rintro l c ⟨seg,_,y,post,rel⟩
    exact next l c y seg post rel)
  exact ⟨n+cost,total⟩

theorem rollbackPlan (put : InodePutIntact) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) (before : Saved rs x.ram) (full : Mode.choice x = none) :
    ∃ cost, Tracked e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ y, Mode.Failed rs x words i y ∧ Matches y (view c)) := by
  have start := Kernel.Proofs.OutOpenBytes.Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.allocate
    hi pc sp bp ino
  rw [full] at start
  refine Bytes.relStepP (b := b) handler rd kc mt start ?_
  rintro l c y s h rel
  apply Bytes.prepend s
  have next : y.pc = 0x203ece := h.pc
  have state : y.regs[13].setWidth 32 ≠ 0 := by rw [h.created]; exact made
  refine Bytes.relStepP (b := b) handler s.ready s.kernel rel
    (Rollback.ForBytes.prepare hi next h.sp h.base h.ino state) ?_
  rintro l1 c1 v s1 g rel1
  apply Bytes.prepend s1
  have inv' : RamfsInv words v.ram := by rw [g.ram]; exact Rollback.entry_inv hi (h.inv hi inv)
  have ret : memLoad v.ram 0x123fec8 64 = 0x203eea := by rw [g.ram,Rollback.entry,pushed_ret]
  have run := put hi hw inv' Ofile.stack (by decide) g.pc g.sp g.arg ret
  refine Bytes.nextFrame (b := b) handler s1.ready s1.kernel rel1 run PutKeptIntact.input
    (fun p hp => .inl (.inl (.inl (SysOpen.widen_kept p hp)))) (by
      rintro z ⟨_,ram'⟩ j hj nonzero q field
      rw [ram'] at nonzero
      exact PutKeptIntact.surviving hi hj Ofile.stack (.inr (.inr nonzero)) q field.inside) ?_
  rintro l2 c2 v' s2 ⟨out,ram⟩ rel2
  apply Bytes.prepend s2
  rw [g.ram,g.bp] at ram
  have back := ScanJournal.Checked.SlotModel.FsRun.Open.Rollback.back g out ram
  refine Bytes.relStepP (b := b) handler s2.ready s2.kernel rel2 (back.mono Bytes.widen) ?_
  rintro l3 c3 u' s3 post rel3
  apply Bytes.prepend s3
  have restore := Kernel.Proofs.OutOpenBytes.Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore
    post.pc post.sp (post.saved hi (h.saved hi before))
  refine Bytes.relStepP (b := b) handler s3.ready s3.kernel rel3 (restore.mono Bytes.widen) ?_
  rintro l4 c4 z s4 result rel4
  exact ⟨0,Tracked.here ⟨s4,z,⟨y,u',h,post,result⟩,rel4⟩⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
