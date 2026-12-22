import Kernel.Proofs.ProcessFilePoolResponse
import Kernel.Proofs.ProcessFilePoolWritePhysical
import Kernel.Proofs.ProcessFileSparseSegment
import Kernel.Proofs.ProcessOutsideEnter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open ProcessOutside.ScheduleProof (SchedulerOf)
open ProcessFiles.WriteLeaf (writeSegment)
open RunGuardCold.Fresh (writeEntry writeDone finishOf writevFreshEntry finishAt writevEndAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n l t k num : Nat} {i : Fin 16} {ip : Addr}

theorem entered (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : ProcessView.nr (traceWith e sig b) j = num) (small : num < 34)
    (part : Interval (traceWith e sig b) j t) :
    ∃ k, j+1 ≤ k ∧ k ≤ t ∧ Keeps (traceWith e sig b) (j+1) k ∧
      ProcessFiles.Arrived w e sig b j i ip num k (traceWith e sig b k) := by
  obtain ⟨r,h,front,le,arr⟩ := KeyHandoff.before_user
    (ProcessOutside.arrivalPlan ent call nr small) rfl call.covered
    (fun hit => hit.1) part.order part.user
  obtain ⟨_,actual,ticks⟩ := front.traced rfl call.covered
  have lo := front.fold (fun a _ => j+1 ≤ a) (Nat.le_refl _)
    (fun _ _ _ _ before _ _ => Nat.le.step before)
  subst h
  exact ⟨r,lo,le,keepsOfFrames (fun a low high =>
    (ticks a low high).2.1.mono fun _ hp => tableBytes hp),arr⟩

private theorem written {C : Prop}
    (path : Span e sig (Writes.policy.check w e sig C) k (traceWith e sig b k) l
      (traceWith e sig b l)) (cov : CoveredPrefix e sig b k) :
    Keeps (traceWith e sig b) k l := by
  obtain ⟨_,_,ticks⟩ := path.traced rfl cov
  intro fd o inode held
  exact IdentityByte.keeps (fun a lo hi => (ticks a lo hi).2) held

theorem writeRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser) :
    Row (fun r => r = 1) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ fd o inode held
  obtain ⟨k,lo,le,prefixKeep,_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ :=
    entered (num := 1) ent call nr (by decide) part
  obtain ⟨ready,seg,source,code⟩ := writeEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := Writes.scalar (C := i ≠ 0) (sig := sig) (k := k)
    call.env rd.world id source trivial ready seg code
  have normal := path.path.history.map
    (Q := ProcessOutside.OutSeg w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w))
    fun _ _ _ _ _ hit => hit.1
  obtain ⟨l,hi,long,ticks,secure,mx,history,_,⟨post,cc⟩,_⟩ :=
    writeSegment normal hm (kp.root.trans src.selected.root) rd.world rfl cov le part.user
  have rp := finishOf ent.src call pre src hist rd kc kp dk fresh hd mt ticks secure mx post
    (fun _ out => writeDone rfl source out) cc
  have one : regRax (traceWith e sig b j).cpu = 1 := BitVec.eq_of_toNat_eq nr
  have reply : Keeps (traceWith e sig b) l t := retryResponse occ schedule ent call rp
    (by rw [one]; unfold Assembly.Slice.RetryNumber; decide) (by omega) hi cov part
  exact prefixKeep.trans (Keeps.trans (written history (cov.mono le)) reply (by omega)) lo held

theorem writevRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser) :
    Row (fun r => r = 3) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ fd o inode held
  obtain ⟨k,lo,le,prefixKeep,_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ :=
    entered (num := 3) ent call nr (by decide) part
  obtain ⟨ready,seg,caller,env,fs,_,io,code⟩ :=
    writevFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := Writes.vector (C := i ≠ 0) (sig := sig) (j := k)
    call.env caller env (by decide) id trivial ready seg fs io code
  have normal := path.path.history.map
    (Q := ProcessOutside.OutSeg w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w))
    fun _ _ _ _ _ hit => hit.1
  obtain ⟨l,hi,long,ticks,secure,mx,history,_,⟨post,cc⟩,_⟩ :=
    writeSegment normal hm (kp.root.trans src.selected.root) rd.world rfl cov le part.user
  have rp := finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (writevEndAt kc ticks secure mx post cc)
  have three : regRax (traceWith e sig b j).cpu = 3 := BitVec.eq_of_toNat_eq nr
  have reply : Keeps (traceWith e sig b) l t := retryResponse occ schedule ent call rp
    (by rw [three]; unfold Assembly.Slice.RetryNumber; decide) (by omega) hi cov part
  exact prefixKeep.trans (Keeps.trans (written history (cov.mono le)) reply (by omega)) lo held

end Kernel.Proofs.Direct.ProcessFilePool
