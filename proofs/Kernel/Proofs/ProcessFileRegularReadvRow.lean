import Kernel.Proofs.ProcessFileRegularReadv
import Kernel.Proofs.ProcessFileRegularSchedule
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.FamilyVectorIOFreshRead
import Kernel.Proofs.FamilyVectorIOParkCase
import Kernel.Proofs.VisitReadFreshAccess
import Kernel.Proofs.SysTransitionStrongPark
import Kernel.Proofs.ProcessRingsParkStep
import Kernel.Proofs.NicAdminMacWriteSteps
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open RunGuardCold.Fresh (Tick toEntry readvFreshEntry finishAt readvEndAt)
open SlotModel.Schedule (roundSlot)
open SlotModel.VectorIO (readvLowFrame readvHighFrame readvRetryReturn readvPreserved
  readvEffects area_highV)
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {k n l : Nat} {R : Resume.Post}

private theorem readvSegment
    (path : Resume.PlanCost e sig
      (SlotModel.VectorIO.SegCheck w e sig (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i) k h) n k h R)
    (hm : restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (hw : valid w) (atK : traceWith e sig b k = h) (cov : CoveredPrefix e sig b l)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t ≤ l, k+n ≤ t ∧
      Span e sig (ParkPaired w e sig b) k h t (traceWith e sig b t) ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) k h t (traceWith e sig b t) ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR (traceWith e sig b t).cpu.MXCSR) ∧
      R t (traceWith e sig b t) := by
  have carry := costCarry
    (X := fun j a _ _ => BootPair.ModelReplay w e sig j a ∧ ReadsAt e sig j a)
    (H := fun _ a => restricted w a.cpu.external ∧ a.cpu.CR3 = h.cpu.CR3)
    path.history ⟨hm,rfl⟩ (by
      intro j a c obs _ hit cur
      have secure := (CodeCheck.control hit).1
      refine ⟨⟨secure.modelReplay cur.1,?_⟩,secure.retain cur.1,secure.kept.root.trans cur.2⟩
      by_cases zero : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise a (sig j)).root,cur.2] at active
        exact root zero slot active
      exact (CodeCheck.check hit).1.2 zero)
  have paired := carry.map (Q := ParkPaired w e sig b) (by
    rintro j a c obs _ ⟨hit,replay,read⟩
    have secure := (CodeCheck.control hit).1
    have tame := (CodeCheck.check hit).1.1
    have kept := NonRow.parkStep (base := b) secure hw tame.1
      (CodeCheck.skip hit) tame.2 slotStores_dma (slotStores_nic hw)
    exact ⟨⟨⟨⟨secure.priv.1,(CodeCheck.control hit).2,secure.run,replay,
      .inl secure.live.uart⟩,trap_guard_at secure read⟩,kept⟩,CodeCheck.paired hit⟩)
  obtain ⟨t,c,steps,hi,⟨raw,long,done⟩,_⟩ :=
    KeyHandoff.before_user paired.toPrefix atK (cov.mono le)
      (fun s => s.1.1.1.kernel) le user
  have actual := (steps.traced atK (cov.mono le)).2.1
  subst c
  exact ⟨t,hi,long,steps,
    raw.map (fun _ _ _ _ _ s => (CodeCheck.control s).1),
    RunGuardCold.mxcsrSpan raw (fun s => (CodeCheck.check s).1.1.2),done⟩

variable {P : Ram → Prop}

theorem readvRetry (plan : ReadvMotion)
    (move : ∀ {m n}, RamfsInv FsRun.poolWords m → ReadMotion m n → P m → P n) :
    RetryRow P 2 := by
  intro w e sig b u ret idle first n flag k x j a t h nr cov le user
  obtain ⟨ready,call,env,fs,pool⟩ := SlotModel.VectorIO.ParkHandler.readvEntry h nr
  obtain ⟨m,pos,path⟩ := plan (sig := sig) (j := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 call env id ready h.facts.segments fs pool (parkCode h.facts)
  obtain ⟨l,hi,long,steps,secure,mx,res,kc,motion⟩ :=
    readvSegment path h.facts.available (SlotModel.SysTransition.ParkHandler.serviceRoot h)
      ready.world h.facts.actual cov le user
  have keep : Carries P (traceWith e sig b) j l := by
    unfold Carries
    rw [h.facts.actual]
    exact move fs.boot.fs motion
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact .inl keep
  have st := retrySp_cases idle
  have low := readvLowFrame st res
  have high := readvHighFrame st res
  exact .inr ⟨m,l,traceWith e sig b l,by omega,lt,keep,
    RunGuardCold.ParkReturn.ofEffects h.facts (steps.map fun _ _ _ _ _ hit => ParkRich.tick hit.1)
      long (readvRetryReturn st h.facts.back (SlotModel.VectorIO.TrapResult.done res))
      (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
      (fun v _ => readvPreserved low high v) (fun v => .inl (readState low v))
      (readvEffects h.facts st secure res)
      (readOrigin h.facts res kc fun p hp => high p (area_highV hp))⟩

theorem readvRow (plan : ReadvMotion)
    (move : ∀ {m n}, RamfsInv FsRun.poolWords m → ReadMotion m n → P m → P n)
    (frame : ReplyFrame P) (scalar : ScalarRow P) (blocked : BlockedRow P) :
    CallRow P (fun nr => nr = 2) := by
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
  obtain ⟨ready,seg,caller,env,fs,pool,_,code⟩ :=
    readvFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,path⟩ := plan (C := i ≠ 0) (sig := sig) (j := k)
    call.env caller env id ready seg fs pool code
  have root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v →
      v = 0 := by
    intro zero v active
    rw [kp.root,src.selected.root,Direct.Schedule.active_slot] at active
    exact (Option.some.inj active).symm.trans zero
  obtain ⟨t,hi,long,steps,secure,mx,post,cc,motion⟩ :=
    readvSegment path hm root rd.world atK cov le next.user
  have ticks : Span e sig (Tick w e sig b) k h t (traceWith e sig b t) :=
    steps.map fun _ _ _ _ _ s => .inr (.inr ⟨ParkRich.tick s.1,s.2⟩)
  have reply := finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (readvEndAt kc ticks secure mx post cc)
  have final := move fs.boot.fs motion (frame before old)
  by_cases park : (view (traceWith e sig b t)).regs[0] = KernelObjects.Dispatch.kBlock
  · have two : regRax (traceWith e sig b j).cpu = 2 := BitVec.eq_of_toNat_eq nr
    exact blocked ent call cov next hi reply
      (by rw [two]; unfold Assembly.Slice.RetryNumber; decide) park (by omega) final
  exact scalar ent call cov next hi reply park (by omega) final

end Kernel.Proofs.Direct.ProcessFiles.Regular
