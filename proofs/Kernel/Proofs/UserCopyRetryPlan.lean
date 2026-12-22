import Kernel.Proofs.UserCopyScanPlan
import Kernel.Proofs.UserCopyDispatchTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open RunGuardCold.ScanLog (TrapTick KernelTick)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel (Ready DataKept KernelHandler KernelState KernelChecked KernelInterruption)
open SlotModel.Trap (Segments)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {o : StepObs} {P : Addr → Prop} {Q : View → Prop} {x : View}

def TrapCursor (i : Fin 16) (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ UserRun.TrapBacked b.cpu.external ∧ Segments b ∧
    SlotModel.Kept a b ∧ DataKept a b ∧ SlotModel.Trap.Caches a b ∧ b.cpu.MXCSR = a.cpu.MXCSR ∧
    ∃ x, Tracked i P n x Q ∧ Direct.Matches x (view b)

theorem trapNormal (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Normal e sig (Watch i (TrapTick P w e sig)) (Resume.Eligible sig) (TrapCursor i P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := mark.checked.1.original.stable mt guard
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      SlotModel.Trap.ordinary (op := op) h back clear
        (atSite.symm ▸ SlotModel.Trap.Site.ofSlot mark.checked.1.original) guard'
    have same : c.cpu.MXCSR = b.cpu.MXCSR := ret.mxcsrOf mark.checked.1.mxcsr
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have control : RunControl b := ⟨fun _ => atSite.symm ▸ mark.checked.1.original.bytes.1,h.masked⟩
    have log : Avoids P (storesAt e (raiseSignal (sig k) b)) := by rw [issue.log]; exact safe _
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨⟨.inr ⟨op,ret⟩,issue.guarded svc stable (safe _)⟩,control⟩,same⟩,
        fun hit => mark.checked.1.skip (atSite.symm.trans hit)⟩,
        fun hit => mark.noEntry.1 (atSite.symm.trans hit),.inr log⟩,atSite.symm ▸ mark.noEntry,mark.rdi hpc mt⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        same.trans mx,_,cont _,(mt.apply _).trans res.ordinary⟩,carry⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem atCursor (proof : Tracked i P n x Q) (mt : Direct.Matches x (view b))
    (more : n ≠ 0) :
    inText b.cpu.RIP ∧ Registry.PC.skip b ∧ NoEntry b.cpu.RIP ∧
      (b.cpu.RIP = lm.blockedRetryPc → regRdi b.cpu = Transport.proc lm i) := by
  cases proof with
  | done => exact (more rfl).elim
  | @issue _ _ _ pc _ mark hpc _ _ _ =>
    have eq : b.cpu.RIP = pc := mt.pc.trans hpc
    exact ⟨eq.symm ▸ mark.checked.1.original.bytes.1,
      fun hit => mark.checked.1.skip (eq.symm.trans hit),eq.symm ▸ mark.noEntry,mark.rdi hpc mt⟩

theorem trapPauses (handler : SlotModel.Trap.Handler w e sig)
    (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Pauses e sig (Watch i (TrapTick P w e sig)) (Resume.Eligible sig) (TrapCursor i P w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,rx⟩ := atCursor proof mt more
  have before : RunControl b := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  have enter := SlotModel.Trap.Interruption.enter p
  have leave := SlotModel.Trap.Interruption.leave p
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans p.matchesView.ordinary⟩,p.consumes⟩
  · exact ⟨⟨⟨⟨⟨enter.guarded stable,before⟩,enter.mxcsr⟩,skip⟩,rx.1.1,.inl enter⟩,rx⟩
  · refine ⟨⟨⟨⟨⟨leave.guarded stable,SlotModel.FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,?_,.inl leave⟩,by
      rw [p.trip.delivery.rip]; unfold NoEntry; decide,
      fun hit => absurd (p.trip.delivery.rip.symm.trans hit) (by decide)⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followTrap (handler : SlotModel.Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : Tracked i P n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (Watch i (TrapTick P w e sig)) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ SlotModel.Kept a c ∧
        DataKept a c ∧ SlotModel.Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : TrapCursor i P w e a Q n k a := ⟨h,back,seg,.refl _,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := TrapCursor i P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (trapNormal stable)
    (trapPauses handler stable) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,keep,data,cache,mx,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.CopyGuard.Dispatch
