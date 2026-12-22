import Kernel.Proofs.PipeRetrySource
import Kernel.Proofs.PipeRetryBody
import Kernel.Proofs.ProcessPipeCallHistory
import Kernel.Proofs.ProcessPipeUnselectedPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

private theorem localEntry (bound : BlockedEndpoint)
    {w e sig b k u ret idle first n flag d x t a p wr}
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (sleep : Sleepers w e sig b d x)
    (start : FirstUser (traceWith e sig b) k)
    (number : (procWord (roundSlot first n) x.cpu.external 14).toNat = scalar wr)
    (choice : selected a.cpu.external (roundSlot first n) a.cpu.GPR[6] p wr)
    (boot : Transport.bootPipe link (traceWith e sig b) t p.val) :
    let i := roundSlot first n
    let s := traceWith e sig b
    ∃ j, j < d ∧ ScalarIssue s k i j p wr ∧ Away s i j t ∧ AttemptEntry s i j t p := by
  have small : scalar wr < 2 := by cases wr <;> decide
  obtain ⟨j,ip,jd,away,saved,mem⟩ := localOrigin h sleep (by omega)
  obtain ⟨call,num,args,identity⟩ := physicalArguments h jd saved
  have s := num.symm.trans number
  have reads := mem (s.symm ▸ small)
  have dt := h.elapsed
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.facts.covered
  have pre := cov.mono (show j ≤ t by omega)
  have fd : a.cpu.GPR[6] = (traceWith e sig b j).cpu.GPR[7] := args.fd
  rw [fd] at choice
  have ep := (bound h jd away (by omega) saved p wr).mpr ⟨choice,boot⟩
  have kj := Nat.le_of_not_lt fun lt => start.2 j lt call.1
  have user : User (traceWith e sig b) j (roundSlot first n) := ⟨call.1,call.2.1⟩
  have ready := ProcessBoundary.ready h.facts.boot pre user
  exact ⟨j,jd,⟨kj,call,s,ep,physicalOwner h.facts.boot pre user ep,
    ready.slot.image.slots _,ready.memory.slots _⟩,away,
    retryEntry h jd args reads boot identity⟩

theorem sleepingPlan (bound : BlockedEndpoint) (lift : LiftPlan)
    (receipts : Receipts) : SleepingPlan := by
  intro w e sig b k l u ret idle first n flag d x t a p wr h sleep
  dsimp only
  intro start cov tl number choice boot
  exact planAtEntry lift receipts.attempts h start cov tl number choice boot
    (localEntry bound h sleep start number choice boot)

theorem scalarSleeping (plan : SleepingPlan) (other : UnselectedPlan) : ScalarSleeping := by
  intro w e sig b u ret idle first n flag d x t a k L dir h
  dsimp only
  intro sleep start cov tl number
  by_cases selectedBoot : ∃ p, selected a.cpu.external (roundSlot first n) a.cpu.GPR[6] p dir ∧
      Transport.bootPipe link (traceWith e sig b) t p.val
  · obtain ⟨p,choice,boot⟩ := selectedBoot
    obtain ⟨j,P,m,_,issue,_,_,pos,path,tick,part⟩ :=
      plan h sleep start cov tl number choice boot
    refine ⟨m,pos,(path.history.map (Q := ParkTick w e sig b) (fun _ _ _ _ _ step => tick _ _ _ _ step)).weaken ?_⟩
    rintro r y ⟨span,_,out,fr,answer⟩
    refine ⟨out,fr,?_⟩
    intro rl q side v xs tv vr hit
    obtain ⟨prefixAt,same⟩ := part r y (by omega) rl span
    have eq := same v tv vr q side xs hit
    subst q
    obtain ⟨dirEq,_⟩ := prefixAt.origin v tv vr side xs hit
    subst side
    exact ⟨issue.role.symm,fun block => (answer rl).1 block v tv vr xs hit⟩
  obtain ⟨m,pos,path⟩ := other h start cov tl number
    (fun q choice boot => selectedBoot ⟨q,choice,boot⟩)
  refine ⟨m,pos,path.weaken ?_⟩
  rintro r y ⟨out,fr,quiet⟩
  exact ⟨out,fr,fun rl q side v xs tv vr hit => (quiet rl v tv vr q side xs hit).elim⟩

end Kernel.Proofs.Direct.PipeRetry
