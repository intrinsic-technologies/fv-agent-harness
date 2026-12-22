import Kernel.Proofs.HighCertTrapSecure
import Kernel.Proofs.UserCopyBoundedTrack
import Kernel.Proofs.UserCopyBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Bounded.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open CopyGuard (Spill Run Logged nmi)
open SlotModel.HighCert (trapOrdinary trapReady trapStores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a b : PlatformState} {x : View} {P : Addr → Prop} {Q : View → Prop}

def Cursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (P : Addr → Prop) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => SlotModel.HighCert.Ready w e b ∧ Trap.Segments b ∧
    ∃ x, Track (Spill (regRsp a.cpu)) (fun _ => False) (fun p _ => P p) n x Q ∧
      Direct.HighCert.Matches (fun _ => False) x (view b)

theorem normal :
    Resume.Normal e sig (Logged e sig a P) (Resume.Eligible sig)
      (Cursor w e a P Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,seg,x,proof,hx⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site ip guard recorded cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ := trapOrdinary h clear site ip hx guard
    obtain ⟨t,issued,svc⟩ := step.bus
    refine ⟨n,c,o,rfl,svc.exactStep,?_,⟨post,step.segments seg,_,cont (reading e sig op i b),?_⟩,carry⟩
    · intro p v hit
      rw [issued.log] at hit
      by_cases low : Spill (regRsp a.cpu) p
      · exact .inl (.inl low)
      · exact .inr (recorded _ p v hit low)
    · have stable : Frame (Resume.StableByte w) t.external.ram c.cpu.external :=
        svc.frame.mono fun _ hp => hp.2
      have eq := issued.ram
      rw [(raised_fields (sig i) b).2.2.2.2.1] at eq
      rw [eq] at stable
      refine ⟨Eq.trans (congrArg (·.RIP) svc.cpu) issued.raw.pc,
        Eq.trans (congrArg (·.GPR) svc.cpu) issued.raw.regs,
        Eq.trans (congrArg (·.RFLAGS) svc.cpu) issued.raw.flags,
        (Direct.HighCert.writeBoth hx.mem _).trans (stable.mono ?_)⟩
      exact fun _ hp => hp.stable h.world (fun _ => id)

theorem pauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (Logged e sig a P) (Resume.Eligible sig)
      (Cursor w e a P Q) (fun n => n = 0) := by
  rintro n i b ⟨h,seg,x,proof,hx⟩ more go
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site hpc _ _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.bytes.1
  obtain ⟨_,d,c,o,r,p⟩ := handler h.toReady seg ip go
  obtain ⟨post,_,res⟩ := trapReady p h
  refine ⟨_,c,p.detour.map ?_,⟨post,p.segments,x,proof,hx.trans res⟩,p.consumes⟩
  exact fun _ _ _ _ _ pause q v hit => .inl (.inr (nmi (trapStores pause q v hit)))

theorem Track.runTrap
    (proof : Track (Spill x.regs[4]) (fun _ => False) (fun p _ => P p) n x Q)
    (handler : Trap.Handler w e sig) (ready : SlotModel.HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : Direct.HighCert.Matches (fun _ => False) x (view b))
    (popped : ∀ z, Q z → z.regs[4].toNat = x.regs[4].toNat + 8) : Run e sig i b P := by
  have sp : regRsp b.cpu = x.regs[4] := by
    change (view b).regs[4] = _
    rw [same.regs]
  have start : Cursor w e b P Q n i b :=
    ⟨ready,seg,x,by rw [sp]; exact proof,same⟩
  have path : Resume.PlanCost e sig (Logged e sig b P) n i b
      (fun _ c => (regRsp c.cpu).toNat = (regRsp b.cpu).toNat + 8) := by
    refine .segment (Inv := Cursor w e b P Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) start normal
      (pauses handler) id (fun step => step) (fun done => done) ?_
    rintro _ _ c rfl ⟨_,_,y,fin,rel⟩
    cases fin with
    | done result =>
      rw [sp]
      change (view c).regs[4].toNat = _
      rw [rel.regs]
      exact popped y result
  intro t le
  rcases path.until le with ⟨j,c,span,_,bound,out⟩ | partialRun
  · exact .inl ⟨j,c,span,bound,out⟩
  · exact .inr partialRun

end Kernel.Proofs.Direct.SlotModel.Bounded.HighCert
