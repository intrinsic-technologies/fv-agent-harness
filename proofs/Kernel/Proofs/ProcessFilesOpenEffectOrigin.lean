import Kernel.Proofs.ProcessFilesOpenEffectFlags
import Kernel.Proofs.ProcessFilesOpenEffectFields
import Kernel.Proofs.ProcessFilesOpenEffectResult
import Kernel.Proofs.ProcessFilesChmodSource
import Kernel.Proofs.ProcessFilesMkdirDelta

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun
open SlotModel.FsRun.SysOpen (AtSplit OpenResolved splitStores accMode)
open ProcessRun (fieldAddr field_nat)
open ProcessView.Files (Inode Can)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h x : PlatformState} {p : Fin 16} {j t l : Nat} {ip : Addr} {z y : View}

def user (x : PlatformState) (p : Fin 16) :=
  (Transport.procField ProcessView.link x p ProcessView.link.procUidOff).toNat

structure Origin (x : PlatformState) (p : Fin 16) (z y : View) : Prop where
  before : Kept x.cpu.external y.ram
  next : Paths.nextInode y.ram ≠ 0
  uid : (Paths.callerUid p y.ram).toNat = user x p
  flags : y.regs[3] = x.cpu.GPR[6]
  mode : y.regs[15] = x.cpu.GPR[2]
  access : y.regs[12] = accMode x.cpu.GPR[6]
  valid : x.cpu.GPR[6].toNat % 4 < 3
  ino : memLoad z.ram 0x123fee4 32 = memLoad y.ram 0x123fee4 32

theorem records (arr : Arrived w e sig b j p ip 4 l h)
    (res : OpenResolved (view h).regs (view h).ram z) :
    Frame FsRun.Metadata (traceWith e sig b j).cpu.external z.ram := by
  refine (arr.scalar.tables.mono fun _ hp => .inl hp).trans (res.frame.mono ?_)
  intro q hq
  have r := FsRun.TableBytes.records (.inl hq)
  refine ⟨r.input,?_⟩
  unfold FsRun.Records at r
  unfold FamilyFiles.Scratch Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ofMeta {m n : Ram} (f : Frame FsRun.Metadata m n) : Kept m n := by
  refine Kept.table (f.mono ?_)
  intro q hq
  exact .inr ⟨hq.1,by unfold Window at hq; omega⟩

theorem origin (arr : Arrived w e sig b j p ip 4 l h)
    (next : Paths.nextInode (traceWith e sig b j).cpu.external ≠ 0)
    (res : OpenResolved (view h).regs (view h).ram z) (hs : AtSplit (view h).regs p z y)
    (ok : (view h).regs[2].setWidth 32 &&& 3#32 ≠ 3#32) :
    Origin (traceWith e sig b j) p z y := by
  have later : Frame FsRun.Records z.ram y.ram := by
    refine (splitStores hs).mono ?_
    intro q hq hit
    unfold FsRun.Records at hq
    unfold Window at hit
    omega
  have both := (records arr res).trans
    (later.mono fun _ hp => FsRun.TableBytes.records (.inl hp))
  refine ⟨ofMeta both,?_,?_,hs.bx.trans arr.scalar.buf,hs.mode.trans arr.scalar.len,
    hs.acc.trans (congrArg accMode arr.scalar.buf),?_,?_⟩
  · have counter : Inside FsRun.Metadata 0x4292e0 8 := by
      refine ⟨by decide,by decide,?_⟩
      intro q lo high
      simp only [BitVec.reduceToNat] at lo high
      exact .inr ⟨by omega,by omega⟩
    exact fun zero => next ((both.load (n := 64) counter).symm.trans zero)
  · have role : Inside FsRun.Records (fieldAddr p 700) 4 := by
      unfold Inside
      rw [field_nat p (by decide)]
      exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩
    have fr : Frame FsRun.Records (view h).ram z.ram := by
      refine res.frame.mono ?_
      intro q hq
      refine ⟨hq.input,?_⟩
      unfold FsRun.Records at hq
      unfold FamilyFiles.Scratch Window
      omega
    exact congrArg BitVec.toNat (((fr.trans later).load (n := 32) role).trans
      ((arr.pathField (off := 700) (by decide) (by decide)).trans
        (ProcessRun.field_load _ p (off := 700) (by decide))))
  · rw [arr.scalar.buf] at ok
    exact validAccess ok
  · rw [hs.ram,read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide)]

omit [Kernel.Proofs.NetworkConfig] in
theorem Origin.can (src : Origin x p z y) {v : Inode} {mask : Nat}
    (yes : Can y.ram v (Paths.callerUid p y.ram).toNat mask) :
    Can x.cpu.external v (user x p) mask := by
  have same := Header.ofFields (src.before v.val v.isLt)
  unfold Can at yes ⊢
  rw [← src.uid,same.modeEq,same.ownerEq]
  exact yes

theorem AtReturn.pool (ans : AtReturn w e sig b j p ip t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p) :
    Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,h,arr,path,_⟩ := ans
  have hw := ent.here.boot.1
  refine (ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))).trans (arr.pool.trans ?_)
  refine path.fold (fun _ d => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external d.cpu.external)
    (.refl _) ?_
  intro _ _ _ _ prev _ hit
  apply prev.trans
  rcases hit.1 with hist | rel | walk
  · exact (SlotModel.ClockRow.checkedOutside hist.1.1.kernel).mono fun _ hp => poolOutside hw hp
  · exact (SlotModel.ClockRow.checkedOutside rel.1.1.kernel).mono fun _ hp => poolOutside hw hp
  exact pathPool hw walk

end Kernel.Proofs.Direct.ProcessFiles.OpenResult
