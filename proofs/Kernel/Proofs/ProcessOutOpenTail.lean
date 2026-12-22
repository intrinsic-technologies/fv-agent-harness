import Kernel.Proofs.ProcessOutOpenRollback
import Kernel.Proofs.ProcessOutOpenAbsent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState} {k : Nat}
  {rs : Direct.ProcessRun.Regs} {m : Ram} {z y u x : View} {p : Fin 16} {i : Nat}

def TailEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a : PlatformState) (rs : Direct.ProcessRun.Regs)
    (x : View) (i : Nat) (p : Fin 16) (d : Fin 32) : Resume.Post :=
  fun l c => SegEnd w e sig b k a l c ∧ ∃ v, (Open.Mode.Outcome rs x poolWords i p d v ∧
    RuntimeTables w v.ram ∧ slotNumber x.ram p d = 0) ∧ Matches v (view c)

theorem tailPlan {d : Fin 32} (put : InodePut) (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a)) (rt : RuntimeTables w x.ram) (hi : i < 256)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10)
    (proc : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (fd : x.regs[2] = BitVec.ofNat 64 d.val) (before : Open.Saved rs x.ram)
    (free : slotNumber x.ram p d = 0) (key : Open.Mode.bits x.ram i ≠ 0x4000 → i ≠ 2)
    (lo : x.regs[13].setWidth 32 ≠ 0 → 4 ≤ i ∧ 3 ≤ (inoParent x.ram i).toNat) :
    ∃ cost, Resume.PlanCost e sig Step cost k a (TailEnd w e sig b k a rs x i p d) := by
  have work : Open.Mode.bits x.ram i ≠ 0x4000 → i ≠ 3 := by
    intro nb e
    rw [e] at nb
    exact nb rt.dir.mode
  have low : Open.Mode.bits x.ram i ≠ 0x4000 → 3 ≤ i := by
    intro nonDir
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | ok
    · exact (nonDir (by unfold Open.Mode.bits; rw [rt.boot.key.root_mode]; decide)).elim
    · exact (nonDir (by unfold Open.Mode.bits; rw [rt.boot.key.dir_mode]; decide)).elim
    · exact (key nonDir rfl).elim
    · exact ok
  cases selected : Open.Mode.choice x with
  | some j =>
    have success := Open.Mode.Outside.success (words := poolWords) (p := p) (d := d) low hi (by unfold poolWords; decide)
      rt.boot.fs pc sp bp proc ino fd before selected
    refine OpenVisit.relStepP (b := b) handler rd kc mt success ?_
    rintro l c v seg out rel
    exact ⟨0,.here ⟨seg,v,⟨.ok selected out,successTables rt hi key work free out,free⟩,rel⟩⟩
  | none =>
    by_cases old : x.regs[13].setWidth 32 = 0
    · have failure := Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.existingError
        hi pc sp bp ino old before selected
      refine OpenVisit.relStepP (b := b) handler rd kc mt failure ?_
      rintro l c v seg out rel
      exact ⟨0,.here ⟨seg,v,⟨.full selected old out,exhaustedTables hi rt out,free⟩,rel⟩⟩
    · obtain ⟨lo4,parent⟩ := lo old
      obtain ⟨cost,path⟩ := rollbackPlan (words := poolWords) (b := b) (k := k) put handler rd kc mt lo4 hi
        (by unfold poolWords; decide) rt.boot.fs pc sp bp ino old before selected parent
      refine ⟨cost,path.weaken ?_⟩
      rintro l c ⟨seg,v,out,rel⟩
      exact ⟨seg,v,⟨.undo selected old out,failedTables lo4 hi rt out,free⟩,rel⟩

theorem existingTailPlan (put : InodePut) (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches u (view a)) (rt : RuntimeTables w z.ram) (res : OpenResolved rs m z)
    (h : AtSplit rs p z y) (proc : rs[7] = Direct.ProcessRun.entryAddr p) (t : TailE p i y u)
    (hi : i < 256) (ino : memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (uid : memLoad z.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0) :
    ∃ d : Fin 32, ∃ cost, Resume.PlanCost e sig Step cost k a (TailEnd w e sig b k a rs u i p d) := by
  obtain ⟨d,fdv,slot⟩ := fdSlot h
  have fr : Frame TailKeep z.ram u.ram := by rw [t.ram]; exact splitFrame h
  have rtU : RuntimeTables w u.ram := by
    rw [t.ram]
    refine rt.frame ((splitStores h).mono ?_)
    intro q hq hit
    unfold Records at hq
    unfold Window at hit
    omega
  refine ⟨d,tailPlan (k := k) (b := b) put handler rd kc mt rtU hi t.pc t.sp t.bp (t.proc.trans (h.caller.trans proc))
    (by rw [t.ram]; exact ino) (by rw [t.fd,fdv]) (res.saved.frame (fr.mono fun _ hq => by unfold TailKeep; exact .inr hq))
    (slotZero (by rw [slotKept fr]; exact slot)) ?_ ?_⟩
  · intro _ e
    obtain ⟨want,wn,grant⟩ := t.granted
    rw [e] at grant
    have uidY : memLoad y.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0 := by
      rw [uidKept (splitFrame h)]
      exact uid
    have rtY : RuntimeTables w y.ram := by rw [← t.ram]; exact rtU
    exact Kernel.Proofs.KernelObjects.Ramfs.SecretInv.key_private rtY.boot.key uidY wn grant
  · intro made
    exact absurd (by rw [t.created]; decide) made

theorem createdTailPlan (put : InodePut) (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches u (view a)) (rt : RuntimeTables w z.ram) (res : OpenResolved rs m z)
    (h : AtSplit rs p z y) (proc : rs[7] = Direct.ProcessRun.entryAddr p) (t : MadeTail y u)
    (safe : ∀ i, i < 256 → memLoad u.ram 0x123fee4 32 = BitVec.ofNat 32 i →
      3 ≤ (inoParent u.ram i).toNat) :
    ∃ i, ∃ d : Fin 32, i < 256 ∧ ∃ cost, Resume.PlanCost e sig Step cost k a (TailEnd w e sig b k a rs u i p d) := by
  obtain ⟨i,m',yc,n,pos,hi,free,low,par,cl,names,ram⟩ := t.made
  obtain ⟨d,fdv,slot⟩ := fdSlot h
  have bounds := inodeAddr_bounds hi
  have fM : Frame Records z.ram m' := by
    refine ((splitStores h).mono ?_).trans (low.mono ?_)
    · intro q hq hit
      unfold Records at hq
      unfold Window at hit
      omega
    · intro q hq hit
      unfold Records at hq
      unfold Window at hit
      omega
  have rtM : RuntimeTables w m' := rt.frame fM
  have lo4 : 4 ≤ i := Direct.FsRun.WorkDir.fresh rtM.dir rtM.boot.key (by omega) free
  obtain ⟨rtN,_⟩ := cl.tables rtM (by omega) hi free par names
  have fr : Frame TailKeep z.ram u.ram := by rw [ram]; exact madeFrame h hi low cl names _
  have rtU : RuntimeTables w u.ram := by
    rw [ram]
    refine rtN.frame (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_)
    intro q hq lo hi'
    unfold Records at hq
    simp only [BitVec.reduceToNat] at lo hi'
    omega
  have idx : memLoad u.ram 0x123fee4 32 = BitVec.ofNat 32 i := by
    rw [ram]
    refine (read_back n 0x123fee4#64 ((bump i).setWidth 32) (by decide) (by decide)).trans ?_
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  refine ⟨i,d,hi,tailPlan (k := k) (b := b) put handler rd kc mt rtU hi t.pc t.sp t.bp (t.proc.trans (h.caller.trans proc)) idx
    (by rw [t.fd,fdv]) (res.saved.frame (fr.mono fun _ hq => by unfold TailKeep; exact .inr hq))
    (slotZero (by rw [slotKept fr]; exact slot)) (fun _ _ => by omega) (fun _ => ⟨lo4,safe i hi idx⟩)⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
