import Kernel.Proofs.ProcessOutOpenSuccess
import Kernel.Proofs.ProcessOutOpenPublish
import Kernel.Proofs.ProcessOutRemoveFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback.Outside
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit (Stage)
open Registry.PC.Avoid (OtherCert markOther)
open Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open Direct.FsRecovery.Inode (links_ea)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {x y : View} {i : Nat}

theorem area (hi : i < 256) (q : Addr) (h : Stage i 24 q) : ¬ SysOpen.Area q := by
  rcases h with old | other | field
  · exact SysOpen.release_area q old
  · have := other.1
    unfold Direct.FsRun.Records at this
    unfold SysOpen.Area Window
    omega
  · have := inodeAddr_bounds hi
    unfold Window at field
    unfold SysOpen.Area Window
    omega

theorem test (pc : x.pc = 0x203ece) :
    OtherCert (Stage i 24) 2 x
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
    OtherCert (Stage i 24) 4 x (Called x i) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip203ed3 rfl unchanged rfl) with [base,links_ea]
  · exact (FsRecovery.Inode.inode hi).sub 28 4 (by decide)
  · exact Stage.fieldStore hi 28 (by decide) (by decide)
  jstep (markOther _ _ ip203edf rfl unchanged rfl) with [Direct.PrepCert.Form.move32X]
  jstep (markOther _ _ ip203ee2 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ ip203ee5 rfl unchanged rfl) 0x2032e0 0x203eea
    (by decide) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · direct_normalize
    simp only [sp]
    exact SysOpen.avoidStack (area hi) _ (by decide) (by decide) _
  direct_normalize
  apply AvoidCert.done
  simp only [sp]
  exact ⟨rfl,by simp,by simp,by simp,by simpa using ino,rfl⟩

theorem prepare (hi : i < 256) (pc : x.pc = 0x203ece) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) : OtherCert (Stage i 24) 6 x (Called x i) := by
  refine (test (i := i) pc).bind (k := 4) ?_
  rintro a ⟨ip,regs,ram⟩
  rw [ite_eq_right made] at ip
  apply (Outside.call hi ip (by rw [regs,sp]) (by rw [regs,base]) (by rw [regs,ino])).weaken
  intro b h
  exact ⟨h.pc,h.sp,by rw [h.bp,regs],by rw [h.bx,regs],h.arg,by rw [h.ram,ram]⟩

theorem parent (hi : i < 256) (h : Mode.After x i none y) :
    inoParent y.ram i = inoParent x.ram i := by
  have fr : Frame (fun q : Addr => q.toNat < 0x629300) x.ram y.ram := by
    refine SysOpen.frameOfWrites (h.frame hi) ?_
    intro q hq r hr
    simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> exact .inl (by dsimp only; omega)
  have bounds := inodeAddr_bounds hi
  have off : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  exact fr.load (a := inodeAddr i + 24) (n := 32)
    ⟨by omega,by omega,fun _ _ _ => by omega⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback.Outside

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.Open
open Registry.PC.Avoid (OtherCert)
open NetRun.DenialVisit (Widen)
open SlotModel.FsRecovery.Close (ReleaseAll)
open RunGuardCold.Fresh (SegEnd)
open ProcessFiles (Update)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k n i words : Nat} {x : View} {rs : Direct.ProcessRun.Regs}
  {P : Addr → Prop} {Q : View → Prop} {S : Resume.Post} {m r u : Ram}

theorem putStep (lo : 4 ≤ i) (hi : i < 256)
    (first : Frame (PutKept m i) m r) (step : Frame (PutKept m i) r u) : Update r u := by
  have bounds := inodeAddr_bounds hi
  have off : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have links : inoNlink r i = inoNlink m i := by
    refine first.load (a := inodeAddr i + 28) (n := 32) ⟨by omega,by omega,?_⟩
    intro p l h
    exact .inr ⟨by unfold Window; omega,.inr (.inl (by unfold Window; omega))⟩
  apply PutKept.update lo hi
  refine step.mono ?_
  intro p hp
  unfold PutKept at hp ⊢
  rw [links] at hp
  exact hp

variable [Kernel.Proofs.NetworkConfig]

theorem nextFrame (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a)) (cert : OtherCert P n x Q)
    (inp : ∀ q, P q → Inputs q) (sub : ∀ q, Widen ReleaseAll q → P q)
    (safe : ∀ {r u}, Frame P x.ram r → Frame P r u → Update r u)
    (next : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ cost, Resume.PlanCost e sig Step cost l c S) :
    ∃ cost, Resume.PlanCost e sig Step cost k a S := by
  have path := follow (k := k) (b := b) handler rd kc mt cert inp sub safe
  obtain ⟨cost,total⟩ := RunGuardCold.Cost.bindVariable path (S := S) (by
    rintro l c ⟨seg,_,y,post,rel⟩
    exact next l c y seg post rel)
  exact ⟨n+cost,total⟩

theorem rollbackPlan (put : InodePut) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (lo : 4 ≤ i) (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) (before : Saved rs x.ram) (full : Mode.choice x = none)
    (safe : 3 ≤ (inoParent x.ram i).toNat) :
    ∃ cost, Resume.PlanCost e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ y, Mode.Failed rs x words i y ∧ Matches y (view c)) := by
  have start := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.allocate
    hi pc sp bp ino
  rw [full] at start
  refine OpenVisit.relStepP (b := b) handler rd kc mt start ?_
  rintro l c y s h rel
  apply prepend s
  have next : y.pc = 0x203ece := h.pc
  have state : y.regs[13].setWidth 32 ≠ 0 := by rw [h.created]; exact made
  have parent : 3 ≤ (inoParent y.ram i).toNat := by rw [Rollback.Outside.parent hi h]; exact safe
  refine nextFrame (b := b) handler s.ready s.kernel rel
    (Rollback.Outside.prepare hi next h.sp h.base h.ino state) (Stage.input hi (by decide))
    (fun _ h => .inl h) (Stage.published lo hi parent) ?_
  rintro l1 c1 v s1 g rel1
  apply prepend s1
  have inv' : RamfsInv words v.ram := by rw [g.ram]; exact Rollback.entry_inv hi (h.inv hi inv)
  have ret : memLoad v.ram 0x123fec8 64 = 0x203eea := by rw [g.ram,Rollback.entry,pushed_ret]
  have run := put hi hw inv' Ofile.stack (by decide) g.pc g.sp g.arg ret
  refine nextFrame (b := b) handler s1.ready s1.kernel rel1 run PutKept.input
    (fun p hp => .inl (SysOpen.widen_kept p hp)) (putStep lo hi) ?_
  rintro l2 c2 v' s2 ⟨out,ram⟩ rel2
  apply prepend s2
  rw [g.ram,g.bp] at ram
  have back := TruncJournal.Checked.SlotModel.FsRun.Open.Rollback.back g out ram
  refine OpenVisit.relStepP (b := b) handler s2.ready s2.kernel rel2 (back.mono widen) ?_
  rintro l3 c3 u' s3 post rel3
  apply prepend s3
  have restore := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore
    post.pc post.sp (post.saved hi (h.saved hi before))
  refine OpenVisit.relStepP (b := b) handler s3.ready s3.kernel rel3 (restore.mono widen) ?_
  rintro l4 c4 z s4 result rel4
  exact ⟨0,.here ⟨s4,z,⟨y,u',h,post,result⟩,rel4⟩⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
