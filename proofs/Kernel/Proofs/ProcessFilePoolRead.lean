import Kernel.Proofs.ProcessFilePoolFresh
import Kernel.Proofs.ProcessOutsideRead
import Kernel.Proofs.ProcessOutScheduleReadPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessOutside.ScheduleProof
open RunGuardCold.Fresh (readEntry readFinish readvFreshEntry finishAt readvEndAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private theorem readKeeps {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k l : Nat} {i : Fin 16}
    (path : Span e sig (Read.Tick w e sig (i ≠ 0) i)
      k (traceWith e sig b k) l (traceWith e sig b l))
    (cv : CoveredPrefix e sig b k) : Keeps (traceWith e sig b) k l := by
  obtain ⟨_,_,ticks⟩ := path.traced rfl cv
  apply keepsOfFrames
  intro r lo hi p hp
  have fr := (ticks r lo hi).2.2.1
  rcases hp with inode | row | slot
  · unfold Window at inode
    exact fr p (.inl (.inr ⟨by omega,by omega⟩))
  · exact fr p (.inr (.inr row))
  exact fr p (.inr (.inl ⟨1,slot⟩))

theorem readRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser) :
    Row (fun r => r = 0) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ fd o inode held
  obtain ⟨k,lo,le,head,_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ :=
    entered (num := 0) ent call nr (by decide) part
  obtain ⟨ready,seg,cr,stk,res,fs,arg,code,_⟩ :=
    readEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := Read.scalarPlan (C := i ≠ 0) (sig := sig) (j := k)
    call.env ready seg id cr stk res fs arg (by decide) code
  have cv := cov.mono le
  obtain ⟨l,c,path,hi,_,len,post,cc⟩ := KeyHandoff.before_user plan.history.toPrefix
    rfl cv (fun hit => hit.2.1) le part.user
  have actual := (path.traced rfl cv).2.1
  subst c
  obtain ⟨ticks,secure,mx⟩ := Read.freshSpan b rd.world hm (kp.root.trans src.selected.root) path
  have rp := readFinish ent.src call pre src hist rd kc kp dk fresh hd mt ticks secure mx post cc
  have raw : regRax (traceWith e sig b j).cpu = 0 := BitVec.eq_of_toNat_eq nr
  have reply : Keeps (traceWith e sig b) l t := retryResponse occ schedule ent call rp
    (by rw [raw]; unfold Assembly.Slice.RetryNumber; decide) (by omega) hi cov part
  exact head.trans (Keeps.trans (readKeeps path cv) reply (by omega)) lo held

theorem readvRow (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser) :
    Row (fun r => r = 2) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part _ fd o inode held
  obtain ⟨k,lo,le,head,_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ :=
    entered (num := 2) ent call nr (by decide) part
  obtain ⟨ready,seg,cr,env,fs,pool,_,code⟩ :=
    readvFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := Read.vectorPlan (C := i ≠ 0) (sig := sig) (j := k)
    call.env cr env id ready seg fs pool code
  have cv := cov.mono le
  obtain ⟨l,c,path,hi,_,len,post,cc⟩ := KeyHandoff.before_user plan.history.toPrefix
    rfl cv (fun hit => hit.2.1) le part.user
  have actual := (path.traced rfl cv).2.1
  subst c
  obtain ⟨ticks,secure,mx⟩ := Read.freshSpan b rd.world hm (kp.root.trans src.selected.root) path
  have rp := finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (readvEndAt kc ticks secure mx post cc)
  have raw : regRax (traceWith e sig b j).cpu = 2 := BitVec.eq_of_toNat_eq nr
  have reply : Keeps (traceWith e sig b) l t := retryResponse occ schedule ent call rp
    (by rw [raw]; unfold Assembly.Slice.RetryNumber; decide) (by omega) hi cov part
  exact head.trans (Keeps.trans (readKeeps path cv) reply (by omega)) lo held

end Kernel.Proofs.Direct.ProcessFilePool
