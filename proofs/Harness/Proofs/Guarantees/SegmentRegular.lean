import Harness.Proofs.Guarantees.SegmentBoundary
import Harness.Proofs.ProcessScrubWindow
import Harness.Proofs.ProcessScrubPhysicalSpec
import Harness.Proofs.ProcessServiceCallsPost

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Segment
open Kernel.Spec.Guarantees.ProcessView (User Call nr)
open Kernel.Spec.Machine (gpr memLoad)
open _root_.Harness.Proofs.ProcessScrub (AtCall BasicStep Step Regular Destinations)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff arrival_iff)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.Runtime (large)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t i j : Nat} {entry s : Slot.CPU}

private theorem allowed (h : mbedSyscallAt entry s) :
    (gpr s 0 = 32 ∨ gpr s 0 = 33) ∧ Destinations s := by
  rcases h with ⟨_,n,_,span,apart,_⟩ | ⟨_,n,_,_,span,apart,_⟩
  · refine ⟨.inl n,fun eq => absurd (n.symm.trans eq) (by decide),
      fun _ => ⟨span,apart⟩,?_⟩
    rintro (eq | eq) <;> exact absurd (n.symm.trans eq) (by decide)
  · exact ⟨.inr n,fun eq => absurd (n.symm.trans eq) (by decide),
      fun eq => absurd (n.symm.trans eq) (by decide),fun _ => ⟨span,apart⟩⟩

theorem quiet (ok : serviceUser r j = true →
    memLoad (slotCpu r j).external (slotCpu r j).RIP 16 = 0x050f →
    mbedSyscallAt entry (slotCpu r j)) : ¬ AtCall r j := by
  rintro ⟨user,opcode,num⟩
  rcases (allowed (ok user opcode)).1 with n | n <;>
    rcases num with (eq | eq) | eq <;> exact absurd (n.symm.trans eq) (by decide)

theorem number (step : mbedTick r i j) (call : Call large r.state 0 j) :
    nr r.state j = 32 ∨ nr r.state j = 33 := by
  have user : User r.state j 0 := ⟨call.1,call.2.1⟩
  have args := ((step.2 (serviceUser_iff.mpr user)).2.2.1 call).2
  change (gpr (slotCpu r j) 0).toNat = 32 ∨ (gpr (slotCpu r j) 0).toNat = 33
  rcases (allowed args).1 with eq | eq
  · exact .inl (congrArg BitVec.toNat eq)
  · exact .inr (congrArg BitVec.toNat eq)

private theorem destination (run : ServiceTrace.Run r k t) (lo : k ≤ j) (lt : j < t)
    (step : mbedTick r i j) (call : Call large r.state 0 j) :
    ∃ s, Boundary r j s ∧ Destinations s := by
  have user : serviceUser r j = true := serviceUser_iff.mpr ⟨call.1,call.2.1⟩
  obtain ⟨clear,args⟩ := (step.2 user).2.2.1 call
  have le := Nat.le_of_lt lt
  obtain ⟨s,b,_,_⟩ := guest run.view lo le user clear (window run lo le user)
  exact ⟨_,b.lifted,(allowed args).2⟩

private theorem miss {off : Nat} (target : serviceUser r (j+1) = true →
    mbedInsideRegion (slotCpu r (j+1)).RIP ∨ ¬ CallbackSite (slotCpu r (j+1)).RIP ∨
    (slotCpu r (j+1)).RIP = pcAt ServiceSite.sendBlock ∨
    (slotCpu r (j+1)).RIP = pcAt ServiceSite.receiveBlock)
    (safe : ¬ mbedInsideRegion (pcAt off) ∧ CallbackSite (pcAt off) ∧
      pcAt off ≠ pcAt ServiceSite.sendBlock ∧ pcAt off ≠ pcAt ServiceSite.receiveBlock) :
    serviceArrival r j off = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,user,ip⟩ := arrival_iff.mp hit
  change (slotCpu r (j+1)).RIP = pcAt off at ip
  have last := target user
  rw [ip] at last
  exact last.elim safe.1 (fun p => p.elim (fun no => no safe.2.1)
    (fun site => site.elim safe.2.2.1 safe.2.2.2))

theorem regular (run : ServiceTrace.Run r k t) (lo : k ≤ j) (lt : j < t)
    (step : mbedTick r i j)
    (target : serviceUser r (j+1) = true → mbedInsideRegion (slotCpu r (j+1)).RIP ∨
      ¬ CallbackSite (slotCpu r (j+1)).RIP ∨
      (slotCpu r (j+1)).RIP = pcAt ServiceSite.sendBlock ∨
      (slotCpu r (j+1)).RIP = pcAt ServiceSite.receiveBlock) : Regular r k t j := by
  have noPage := miss (off := ServiceSite.pageConsumed) target
    (by unfold mbedInsideRegion mbedCode; decide)
  have noPost := miss (off := ServiceSite.post) target
    (by unfold mbedInsideRegion mbedCode; decide)
  have noErase := miss (off := ServiceSite.erase) target
    (by unfold mbedInsideRegion mbedCode; decide)
  refine ⟨Step.ofFrame ?_ ?_,fun h => by simp [noErase] at h⟩
  · refine ⟨?_,?_,destination run lo lt step,?_,fun h => by simp [noPost] at h⟩
    · intro call
      left
      rcases number step call with eq | eq <;> rw [eq] <;> decide
    · intro call eq
      have n := number step call
      omega
    · intro user after a ka aj launch
      exact ⟨noPage,.inr ⟨slotCpu r j,slotCpu r (j+1),
        ⟨rfl,fun _ _ => rfl,fun _ => rfl⟩,⟨rfl,fun _ _ => rfl,fun _ => rfl⟩,
        (step.2 user).2.2.2.1 after⟩⟩
  · intro user away none
    exact (step.2 (serviceUser_iff.mpr user)).2.2.2.2
      (Bool.eq_false_iff.mpr (fun h => away (serviceUser_iff.mp h))) none

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Segment
