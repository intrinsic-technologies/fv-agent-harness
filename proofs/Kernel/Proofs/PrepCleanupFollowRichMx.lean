import Kernel.Proofs.PrepCleanupFollowRich
import Kernel.Proofs.SlotModelMxcsr

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Registry.PC.Journal (kept kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {x : View} {Q : View → Prop}

def TrapCursorMx (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n k c => TrapCursor w e b Q n k c ∧ c.cpu.MXCSR = b.cpu.MXCSR

theorem richNormalMx :
    Resume.Normal e sig (RichStep w e sig) (Resume.Eligible sig) (TrapCursorMx w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨⟨h,ba,seg,keep,data,cache,x,proof,mt⟩,mx⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    have trapSite : Trap.Site pc op := .ofSlot site.original.site
    obtain ⟨guard',eq⟩ := trapSite.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      Trap.ordinary (op := op) h ba clear (atSite.symm ▸ trapSite) guard'
    have same : c.cpu.MXCSR = a.cpu.MXCSR := ret.mxcsrOf site.original.stable
    rw [eq] at res
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue
    have files : Frame kept a.cpu.external c.cpu.external :=
      trapIssueFrame (P := kept) issue ret.before.world svc
        (fun _ hp => kept_input hp) fun p v hit hp => (safe _).2 p v hit hp
    have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
      issue.beforeStore (safe _).1
    have control : RunControl a := ⟨fun _ => atSite.symm ▸ trapSite.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨.inr ⟨op,ret⟩,control⟩,files,before⟩,
        fun hit => site.skip (atSite.symm.trans hit)⟩,
      ⟨⟨post,bc,ret.segments seg,keep.trans ret.kept,
        data.trans ret.data,cache.trans ret.caches,_,cont _,(mt.apply _).trans res⟩,same.trans mx⟩,carry⟩

theorem richPausesMx (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (RichStep w e sig) (Resume.Eligible sig) (TrapCursorMx w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨⟨h,ba,seg,keep,data,cache,x,proof,mt⟩,mx⟩ more go
  have no : Registry.PC.skip a := fun eq =>
    (Registry.PC.Journal.Cert.mx proof).next more (mt.pc.symm.trans eq)
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.original.site.bytes.1
  have before : RunControl a := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  have enter := (Trap.Interruption.enter p).mxcsr
  have leave := (Trap.Interruption.leave p).mxcsr
  exact ⟨_,c,Registry.PC.detour p.trip no
      ⟨⟨.inl (.enter p),before⟩,pauseKept (.enter p),(Trap.Interruption.enter p).beforeStore⟩
      ⟨⟨.inl (.leave p),Journal.mid p⟩,pauseKept (.leave p),(Trap.Interruption.leave p).beforeStore⟩,
    ⟨⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,(leave.trans enter).trans mx⟩,p.consumes⟩

theorem followRichMx (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Registry.PC.Journal.Cert n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (RichStep w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : TrapCursorMx w e b Q n k b := ⟨⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩,rfl⟩
  refine .segment (G := Resume.Eligible sig) (Inv := TrapCursorMx w e b Q)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start richNormalMx
    (richPausesMx (Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨hc,bc,sc,keep,data,cache,y,fin,my⟩,mx⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,mx,y,out,my⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
