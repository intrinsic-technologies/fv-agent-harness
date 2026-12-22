import Kernel.Proofs.FsSyscallOpenPlanSplit
import Kernel.Proofs.FsSyscallPipe2Final
import Kernel.Proofs.FsSyscallOpenRollbackTables
import Kernel.Proofs.FsRunEmpty
import Kernel.Proofs.ProcessRunFpCopy
import Kernel.Proofs.FsSyscallOpenMade

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inodeAddr_bounds)
open Kernel.Proofs.KernelObjects.FdPipe (firstFree procAddr slotNumber)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {rs : Direct.ProcessRun.Regs} {m n r : Ram} {z y u x : View}
  {p : Fin 16} {i : Nat}

def TailKeep (q : Addr) : Prop :=
  (0x20d000 ≤ q.toNat ∧ q.toNat < 0x222ae0) ∨ Window 0x123fee8 56 q

theorem fdSlot (h : AtSplit rs p z y) : ∃ d : Fin 32, y.regs[2] = BitVec.ofNat 64 d.val ∧
    memLoad z.ram (Transport.fdAddr Direct.FsRun.lm p d) 16 = 0 := by
  have ok := h.fdOk
  rcases Pipe2.firstFree_cases (m := z.ram) (a := procAddr p) 32 0 with ⟨e,_⟩ | ⟨j,_,hj,e,zr,_⟩
  · rw [e] at ok
    exact absurd ok (by decide)
  · refine ⟨⟨j,by omega⟩,by rw [h.fd,e],?_⟩
    rw [← Pipe2.slot_fd]
    exact zr

theorem slotZero {d : Fin 32} (h : memLoad m (Transport.fdAddr Direct.FsRun.lm p d) 16 = 0) :
    slotNumber m p d = 0 := by
  rw [Kernel.Proofs.KernelObjects.FdPipe.Linked.slotNumber_eq,Direct.FsRun.linked_slot,h]
  rfl

theorem slotKept (fr : Frame TailKeep m n) (d : Fin 32) :
    memLoad n (Transport.fdAddr Direct.FsRun.lm p d) 16 =
      memLoad m (Transport.fdAddr Direct.FsRun.lm p d) 16 := by
  have e := Pipe2.fd_nat' p d
  have hp := p.isLt
  have hd := d.isLt
  exact fr.load ⟨by omega,by omega,fun q lo hi => by unfold TailKeep; exact .inl ⟨by omega,by omega⟩⟩

theorem uidKept (fr : Frame TailKeep m n) :
    memLoad n (Direct.ProcessRun.entryAddr p + 700) 32 =
      memLoad m (Direct.ProcessRun.entryAddr p + 700) 32 := by
  have e := Kernel.Proofs.Direct.SlotModel.ProcessRun.entry_nat p
  have hp := p.isLt
  have l : (700 : BitVec 64).toNat = 700 := rfl
  have t : (Direct.ProcessRun.entryAddr p + 700).toNat = 0x20d210 + 912*p.val + 700 := by
    rw [BitVec.toNat_add,e,l]
    omega
  exact fr.load ⟨by omega,by omega,fun q lo hi => by unfold TailKeep; exact .inl ⟨by omega,by omega⟩⟩

theorem splitStores (h : AtSplit rs p z y) :
    Frame (fun q : Addr => ¬ Window 0x123fec0 16 q) z.ram y.ram := by
  have st := allocStores z.ram (0x123ff10 : Addr)
  rw [← h.ram] at st
  exact st

theorem splitFrame (h : AtSplit rs p z y) : Frame TailKeep z.ram y.ram := by
  refine (splitStores h).mono ?_
  intro q hq hit
  unfold TailKeep Window at hq
  unfold Window at hit
  omega

theorem madeFrame {m' n : Ram} {yc : View} (h : AtSplit rs p z y) (hi : i < 256)
    (low : Frame (fun q : Addr => ¬ Window 0x123fe00 0xe8 q) y.ram m') (cl : OpenCleared m' i yc)
    (names : Frame (Paths.nameOutside i) (openHeadRam yc.ram i) n) (v : BitVec 32) :
    Frame TailKeep z.ram (memStore n 0x123fee4#64 v) := by
  have bounds := inodeAddr_bounds hi
  refine Frame.afterWrite _ _ _ ((((splitFrame h).trans (low.mono ?_)).trans (cl.frame.mono ?_)).trans
    ((openWrites hi names).mono ?_)) (by decide) ?_
  · intro q hq hit
    unfold TailKeep Window at hq
    unfold Window at hit
    omega
  · intro q hq
    unfold openClearOutside
    refine ⟨?_,?_,?_⟩
    · unfold TailKeep at hq
      rcases hq with lo | sv
      · exact Records.input (by unfold Records; exact ⟨by omega,by omega⟩)
      · exact saved_window q sv
    · intro hit
      unfold TailKeep Window at hq
      unfold Window at hit
      omega
    · intro hit
      unfold TailKeep Window at hq
      unfold Window at hit
      omega
  · intro q hq
    unfold TailKeep Window at hq
    unfold Paths.mkdirUntouched
    refine ⟨?_,?_,?_⟩ <;> (unfold Window; omega)
  · intro q hq lo hi'
    unfold TailKeep Window at hq
    simp only [BitVec.reduceToNat] at lo hi'
    omega

theorem tailCert {d : Fin 32} (rt : RuntimeTables w x.ram) (hi : i < 256)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10)
    (proc : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (fd : x.regs[2] = BitVec.ofNat 64 d.val) (before : Open.Saved rs x.ram)
    (free : slotNumber x.ram p d = 0) (key : Open.Mode.bits x.ram i ≠ 0x4000 → i ≠ 2)
    (lo : x.regs[13].setWidth 32 ≠ 0 → 4 ≤ i) :
    LeafCert ReleaseAll (Open.Mode.total x i) x (fun v =>
      Open.Mode.Outcome rs x poolWords i p d v ∧ RuntimeTables w v.ram ∧ slotNumber x.ram p d = 0) := by
  have work : Open.Mode.bits x.ram i ≠ 0x4000 → i ≠ 3 := by
    intro nb e
    rw [e] at nb
    exact nb rt.dir.mode
  refine (Open.Mode.Lift.finish hi (by unfold poolWords; decide) rt.boot.fs pc sp bp proc ino fd
    before).weaken fun v out => ⟨out,?_,free⟩
  exact match out with
    | .ok _ post => successTables rt hi key work free post
    | .full _ _ post => exhaustedTables hi rt post
    | .undo _ made post => failedTables (lo made) hi rt post

theorem existingTail (rt : RuntimeTables w z.ram) (res : OpenResolved rs m z)
    (h : AtSplit rs p z y) (proc : rs[7] = Direct.ProcessRun.entryAddr p) (t : TailE p i y u)
    (hi : i < 256) (ino : memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (uid : memLoad z.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0) :
    ∃ d : Fin 32, LeafCert ReleaseAll (Open.Mode.total u i) u (fun v =>
      Open.Mode.Outcome rs u poolWords i p d v ∧ RuntimeTables w v.ram ∧ slotNumber u.ram p d = 0) := by
  obtain ⟨d,fdv,slot⟩ := fdSlot h
  have fr : Frame TailKeep z.ram u.ram := by rw [t.ram]; exact splitFrame h
  have rtU : RuntimeTables w u.ram := by
    rw [t.ram]
    refine rt.frame ((splitStores h).mono ?_)
    intro q hq hit
    unfold Records at hq
    unfold Window at hit
    omega
  refine ⟨d,tailCert rtU hi t.pc t.sp t.bp (t.proc.trans (h.caller.trans proc))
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

theorem createdTail (rt : RuntimeTables w z.ram) (res : OpenResolved rs m z)
    (h : AtSplit rs p z y) (proc : rs[7] = Direct.ProcessRun.entryAddr p) (t : MadeTail y u) :
    ∃ i, ∃ d : Fin 32, i < 256 ∧ LeafCert ReleaseAll (Open.Mode.total u i) u (fun v =>
      Open.Mode.Outcome rs u poolWords i p d v ∧ RuntimeTables w v.ram ∧ slotNumber u.ram p d = 0) := by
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
  refine ⟨i,d,hi,tailCert rtU hi t.pc t.sp t.bp (t.proc.trans (h.caller.trans proc)) ?_
    (by rw [t.fd,fdv]) (res.saved.frame (fr.mono fun _ hq => by unfold TailKeep; exact .inr hq))
    (slotZero (by rw [slotKept fr]; exact slot)) (fun _ _ => by omega) (fun _ => lo4)⟩
  rw [ram]
  refine (read_back n 0x123fee4#64 ((bump i).setWidth 32) (by decide) (by decide)).trans ?_
  apply BitVec.eq_of_toNat_eq
  simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
