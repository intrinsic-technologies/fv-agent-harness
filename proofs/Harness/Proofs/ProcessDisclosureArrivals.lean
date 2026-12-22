import Harness.Proofs.ProcessDisclosureCapture
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessPipeFreshDispatch
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.KeyHandoffFirst
import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.FsRunFileFields

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.ProcessPipeCall (FreshQuiet freshIssueQuiet)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (kept_files)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {j n u l num : Nat} {p : Fin 16} {ip : Addr}

theorem sameAtArrival (boot : Booted pin r.world r.env r.initial)
    (issued : IssuedCall r.world r.env r.signals r.initial j p n ip)
    {a : PlatformState}
    (arrival : ProcessFiles.Arrived r.world r.env r.signals r.initial j p ip num u a) :
    BlockFrame.Same r.state p j u := by
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  obtain ⟨k,x,pre,src,hist,_⟩ := arrival
  have jk : j < k := pre.fold (fun d _ => j < d) (Nat.lt_succ_self _)
    (fun _ _ _ _ h _ _ => Nat.lt_succ_of_lt h)
  have ju : j < u := hist.fold (fun d _ => j < d) jk
    (fun _ _ _ _ h _ _ => Nat.lt_succ_of_lt h)
  have cov := sim.covered.mpr src.covered
  have first := (freshIssueQuiet sim issued).trans
    (FreshQuiet.span sim cov (sim.state (sim.covered.mpr issued.covered)) pre fun s => s.files)
  have last := FreshQuiet.span sim (sim.covered.mpr (hist.traced src.state src.covered).1)
    ((sim.state cov).trans src.state) hist fun s => s.1.frame.mono kept_files
  have quiet : FreshQuiet r.state j u := first.trans last
  have le := Nat.le_of_lt ju
  refine BlockFrame.Same.of_channels le ?_
    (FsRun.SameChannels.of_files (quiet.frame le (Nat.le_refl _)))
  intro i prior t after before
  obtain ⟨small,_,lo,_,used⟩ := prior
  have kept := FsRun.SameChannels.of_files (quiet.frame (Nat.le_of_lt after) before)
  exact (kept.used ⟨i,small⟩).symm.trans (used j lo (Nat.le_refl _))

theorem atArrivalPrior (cov : r.Covered l)
    (call : Transport.entered Harness.Spec.Runtime.large r.state j p)
    (nr : (r.state j).cpu.GPR[0].toNat = num) (small : num < 34)
    (lt : j < l) (user : (r.state l).cpu.CPL = 3) :
    PhysicalEntry LiveQueueVisits r.world r.env r.signals r.initial j p ∧
    ∃ n ip u, IssuedCall r.world r.env r.signals r.initial j p n ip ∧
      j < u ∧ u < l ∧ (∀ t, j < t → t < u → (r.state t).cpu.RIP ≠ 0x200cae) ∧
      BlockFrame.Same r.state p j u ∧
      ProcessFiles.Arrived r.world r.env r.signals r.initial j p ip num u
        (Kernel.Proofs.Checked.Execution.traceWith r.env r.signals r.initial u) := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have entry : ProcessView.Call pin r.state p j := by rw [pin_eq_pinned]; exact call
  obtain ⟨ent,n,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono lt) entry
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have state (v : Nat) (le : v ≤ l) :
      r.state v = Kernel.Proofs.Checked.Execution.traceWith r.env r.signals r.initial v :=
    sim.state (cov.mono le)
  rw [state j (Nat.le_of_lt lt)] at nr
  rw [state l (Nat.le_refl _)] at user
  have plan := ProcessFiles.arrival ent issued nr small
  obtain ⟨u,x,path,bound,arrived⟩ := KeyHandoff.before_user plan rfl issued.covered
    (fun s => s.2.1) lt user
  have past : j < u := path.fold (fun d _ => j < d) (Nat.lt_succ_self _)
    (fun _ _ _ _ h _ _ => Nat.lt_succ_of_lt h)
  have actual := (path.traced rfl issued.covered).2.1
  subst x
  have prior (t : Nat) (lo : j < t) (hi : t < u) : (r.state t).cpu.RIP ≠ 0x200cae := by
    rw [state t (Nat.le_trans (Nat.le_of_lt hi) bound)]
    exact ((path.traced rfl issued.covered).2.2 t lo hi).2.2
  refine ⟨ent,n,ip,u,issued,past,?_,prior,sameAtArrival (r := r) boot issued arrived,arrived⟩
  rcases Nat.eq_or_lt_of_le bound with rfl | earlier
  · obtain ⟨_,_,_,_,_,ready,_⟩ := arrived
    exact absurd (user.symm.trans ready.core.priv) (by decide)
  exact earlier

theorem pendingAtReturn (cov : r.Covered l)
    (next : ProcessView.Next r.state p j l)
    (small : ProcessView.nr r.state j < 4) :
    BlockFrame.Pending r.state p j l := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have kept := ProcessSwitch.nextLive boot cov next
  refine ⟨next.start,small,next.away,?_⟩
  intro t lo hi
  have actual : r.state t = _ := sim.state (cov.mono hi)
  rw [actual]
  exact kept t lo hi

end Harness.Proofs.ProcessDisclosure.Capture
