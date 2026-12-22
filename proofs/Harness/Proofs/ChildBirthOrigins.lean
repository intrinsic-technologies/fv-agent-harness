import Kernel.Proofs.ChildBirthHistory
import Harness.Proofs.ChildBirthSpec
import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessForkWords
import Kernel.Proofs.ProcessSwitchTarget

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (pid link)
open Kernel.Proofs.Direct
open SlotModel.Kill (DistinctPids stateWord pidWord)
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {t j birth k : Nat} {p q : Fin 16} {fork : Event}

private theorem bootPin (r : KernelRun) : Booted pin r.world r.env r.initial := by
  rw [pin_eq_pinned]
  exact r.boot

theorem childOrigins (cov : r.Covered t) :
    PhysicalOrigins r (userStart r t) (t - userStart r t) := by
  intro j p _ hi big user
  have sub := (ProcessCut.covered cov).mono hi
  rcases (ProcessCut.start r t).2 with first | ⟨_,none⟩
  · obtain ⟨parent,i,l,lo,lt,issue,nr,applied,ok,eq,_,role,keep⟩ :=
      ProcessFiles.forkLineageOf ProcessFiles.forkReplay (bootPin r) first sub user big
    rw [pin_eq_pinned] at issue
    exact ⟨parent,i,l,lo,lt,issue,BitVec.eq_of_toNat_eq nr,applied,ok,eq.symm,role,keep⟩
  · rw [Nat.add_sub_of_le (ProcessCut.start r t).1] at hi
    exact (none j hi user.1).elim

theorem origins : AtCuts PhysicalOrigins :=
  fun _ _ _ _ cov => childOrigins cov

theorem usedPids (cov : r.Covered t) (lo : j ≤ t) (user : (r.state j).cpu.CPL = 3) :
    DistinctPids (r.state t).cpu.external := by
  have boot := bootPin r
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have finish : r.state t = _ := sim.state cov
  have earlier : r.state j = _ := sim.state (cov.mono lo)
  rw [finish]
  rw [earlier] at user
  exact (ProcessSwitch.familyAt boot (sim.covered.mp cov) ⟨j,lo,user⟩ rfl).unique

theorem sameLiveSlot (cov : r.Covered birth) (lo : j ≤ birth)
    (user : (r.state j).cpu.CPL = 3)
    (a : Transport.live link (r.state birth) p) (b : Transport.live link (r.state birth) q)
    (id : (pid r.state birth p).toNat = (pid r.state birth q).toNat) : p = q := by
  have same := UInt32.toNat_inj.mp id
  have pidEq (v : Fin 16) :
      pidWord (r.state birth).cpu.external v = (pid r.state birth v).toBitVec :=
    ProcessRun.field_load _ _ (off := 692) (by decide)
  apply usedPids cov lo user p q (Kernel.Proofs.Direct.ChildBirth.used a)
    (Kernel.Proofs.Direct.ChildBirth.used b)
  rw [pidEq,pidEq,same]

end Harness.Proofs.ProcessDisclosure.Capture
