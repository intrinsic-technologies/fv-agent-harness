import Kernel.Proofs.FsSyscallOpenPlanTail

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

theorem existingSelected (rt : RuntimeTables w z.ram) (res : OpenResolved rs m z)
    (h : AtSplit rs p z y) (proc : rs[7] = Direct.ProcessRun.entryAddr p) (t : TailE p i y u)
    (hi : i < 256) (ino : memLoad y.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (uid : memLoad z.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0) :
    ∃ d : Fin 32, y.regs[2] = BitVec.ofNat 64 d.val ∧ LeafCert ReleaseAll (Open.Mode.total u i) u (fun v =>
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
  refine ⟨d,fdv,tailCert rtU hi t.pc t.sp t.bp (t.proc.trans (h.caller.trans proc))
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

theorem createdSelected (rt : RuntimeTables w z.ram) (res : OpenResolved rs m z)
    (h : AtSplit rs p z y) (proc : rs[7] = Direct.ProcessRun.entryAddr p) (t : MadeTail y u) :
    ∃ i, ∃ d : Fin 32, i < 256 ∧ y.regs[2] = BitVec.ofNat 64 d.val ∧ LeafCert ReleaseAll (Open.Mode.total u i) u (fun v =>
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
  refine ⟨i,d,hi,fdv,tailCert rtU hi t.pc t.sp t.bp (t.proc.trans (h.caller.trans proc)) ?_
    (by rw [t.fd,fdv]) (res.saved.frame (fr.mono fun _ hq => by unfold TailKeep; exact .inr hq))
    (slotZero (by rw [slotKept fr]; exact slot)) (fun _ _ => by omega) (fun _ => lo4)⟩
  rw [ram]
  refine (read_back n 0x123fee4#64 ((bump i).setWidth 32) (by decide) (by decide)).trans ?_
  apply BitVec.eq_of_toNat_eq
  simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
