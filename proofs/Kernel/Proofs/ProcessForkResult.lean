import Kernel.Proofs.ProcessForkFinish
import Kernel.Proofs.ProcessForkChild

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall)
open SlotModel.ProcessRun (pidFull)
open SlotModel.ProcessRun.Family (forkCopySource beforeReply CopiedAt ForkRunL)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n l : Nat}
  {b : PlatformState} {p : Fin 16} {ip : Addr}

def ShortAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) : Resume.Post := fun t d =>
  ForkRefusedAt w e sig b j p ip 0xffffffffffffffff t d ∨
  ForkRefusedAt w e sig b j p ip 0xfffffffffffffff5 t d ∨ ForkExhaustedAt w e sig b j p ip t d

def ForkVisitAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) : Resume.Post := fun t d =>
  let path := Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1))
  (path t d ∧ ShortAt w e sig b j p ip t d) ∨
    ∃ k f, path k f ∧ CopiedAt w e sig b j p ip k f t d

theorem ForkVisitAt.outcome {t : Nat} {d : PlatformState}
    (hit : ForkVisitAt w e sig b j p ip t d) : ForkAt w e sig b j p ip t d := by
  rcases hit with ⟨_,a | a | a⟩ | ⟨k,f,_,h,x,c,src,rest⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr ⟨h,x,c,k,f,src,rest⟩))

theorem forkBeforeCopy (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip) (nr : regRax (traceWith e sig b j).cpu = 22) :
    Resume.PrefixPlan e sig (ForkChecked w e sig b p) (j+1) (traceWith e sig b (j+1))
      (fun k f => ShortAt w e sig b j p ip k f ∨ ∃ h x c, ForkCopyFrom w e sig b j p ip h x c k f) := by
  by_cases closed : field (traceWith e sig b j) p lm.procCanForkOff = 0
  · have plan := forkRefusedPlan (cost := 187) (v := 0xffffffffffffffff) call
      fun src => forkDeniedEarly src.origin nr closed
    exact (plan.map (Q := ForkChecked w e sig b p) fun _ _ _ _ _ hit => ⟨.inl (.inl hit.1),hit.2⟩).weaken
      fun post => .inl (.inl post)
  by_cases full : pidFull (traceWith e sig b j).cpu.external
  · have plan := forkRefusedPlan (cost := 189) (v := 0xfffffffffffffff5) call
      fun {_ a} src => forkFullEarly src.origin nr closed (by
        unfold pidFull at *
        have h : memLoad (view a).ram 0x20d1f4 32 =
            memLoad (traceWith e sig b j).cpu.external 0x20d1f4 32 :=
          src.frame.load (n := 32) (by direct_bounds)
        rw [h]
        exact full)
    exact (plan.map (Q := ForkChecked w e sig b p) fun _ _ _ _ _ hit => ⟨.inl (.inl hit.1),hit.2⟩).weaken
      fun post => .inl (.inr (.inl post))
  apply (forkEntryPlan ent call nr).bind
  intro h x here
  apply (forkScanPlan here call.env closed full).bind
  rintro u y (empty | found)
  · exact .here (.inl (.inr (.inr empty)))
  exact (forkCopySource ent call closed full found).weaken fun post => .inr post

theorem forkVisitPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip) (nr : regRax (traceWith e sig b j).cpu = 22) :
    Resume.PrefixPlan e sig ForkPrior (j+1) (traceWith e sig b (j+1))
      (ForkVisitAt w e sig b j p ip) := by
  apply ((forkBeforeCopy ent call nr).history.map (Q := ForkPrior)
    (fun _ _ _ _ _ hit => ⟨trivial,hit.2⟩)).bind
  rintro k f ⟨pre,out⟩
  have path := pre.map (Q := ForkRunL w e sig b p) fun _ _ _ _ _ hit => hit.1
  rcases out with short | ⟨_,_,_,src⟩
  · exact .here (.inl ⟨path,short⟩)
  exact (beforeReply call.env src).weaken fun post => .inr ⟨k,f,path,post⟩

theorem forkPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip) (nr : regRax (traceWith e sig b j).cpu = 22) :
    Resume.PrefixPlan e sig ForkPrior (j+1) (traceWith e sig b (j+1))
      (ForkAt w e sig b j p ip) :=
  (forkVisitPlan ent call nr).weaken fun post => post.outcome

theorem forkResult (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 22)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
      ForkAt w e sig b j p ip t (traceWith e sig b t) :=
  atResult call.covered (forkPlan ent call (BitVec.eq_of_toNat_eq nr))
    (fun _ _ hit => hit.status) lt seen

end Kernel.Proofs.Direct.ProcessFiles
