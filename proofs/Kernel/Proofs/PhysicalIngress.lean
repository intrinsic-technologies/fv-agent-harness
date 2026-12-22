import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.Checked.Ingress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Refinement
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PinnedKernel

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem Match.boundaryOfChecked {f : PlatformEnv} {c : PlatformState}
    (left : Match e sig b) (right : Match f sig c) (cov : CoveredPrefix e sig b k)
    (h : Checked.Execution.MatchedBoundary e b f c sig k) :
    MatchedBoundary e b f c sig k := by
  have next := right.covered.mpr h.1
  refine ⟨next,?_⟩
  rw [left.stepped cov,right.stepped next]
  exact h.2

private theorem postIo (p : Replays) (boot : Booted Kernel.Proofs.selectedKernel w e b)
    (run : Match e sig b) (cov : CoveredPrefix e sig b (k + 1)) :
    postIoNic e (steppedWith e sig b k) =
      Checked.postIoNic e (Checked.Execution.steppedWith e sig b k) := by
  rw [run.stepped (cov.mono (Nat.le_succ _))]
  let x := Checked.Execution.steppedWith e sig b k
  unfold postIoNic Checked.postIoNic
  cases hr : retiredMemory e x with
  | none => rfl
  | some r =>
    have replay := p (other := r) boot (run.covered.mp cov) hr (fun _ _ => rfl)
    exact congrArg (fun d => some (NicState.mk x.nic.cfg d)) replay.io.nic

private theorem live (p : Replays) (boot : Booted Kernel.Proofs.selectedKernel w e b)
    (run : Match e sig b) (cov : CoveredPrefix e sig b k)
    {accept : ByteArray → Bool} {pa : BitVec 64}
    (h : LiveAcceptedRxByte accept e sig b k pa) :
    Checked.LiveAcceptedRxByte accept e sig b k pa := by
  obtain ⟨t,lt,frame,pos,id,v,store,free,mid⟩ := h
  have obs := run.obs (k := t) (cov.mono lt)
  refine ⟨t,lt,?_,pos,id,v,?_,?_,?_⟩
  · rw [← obs]
    exact frame
  · rw [← obs]
    exact store
  · intro u lo hi
    rw [← run.state (cov.mono hi)]
    exact free u lo hi
  · intro j lo hi nic hn
    exact mid j lo hi nic ((postIo p boot run (cov.mono hi)).trans hn)

omit [Kernel.Proofs.NetworkConfig] in
private theorem bootRx {art : KernelArtifact} (h : Booted art w e b)
    (rx : Nat → Option ByteArray) : Booted art w { e with rxFrames := rx } b :=
  ⟨h.1,h.2.1,h.2.2⟩

theorem Replays.isolation (p : Replays) (h : Checked.selectedIngressIsolation) :
    selectedIngressIsolation := by
  intro w e sig rx n b boot same cov
  let f := { e with rxFrames := rx }
  have boot' : Booted Kernel.Proofs.selectedKernel w f b := bootRx boot rx
  have left : Match e sig b := p.matchRun boot
  have right : Match f sig b := p.matchRun boot'
  obtain ⟨boundary,states⟩ := h w e sig rx n b boot same (left.covered.mp cov)
  have pair := left.boundaryOfChecked right cov boundary
  refine ⟨pair,?_⟩
  intro k le
  dsimp only
  have lc := cov.mono le
  have rc := pair.1.mono le
  rw [left.state lc,right.state rc]
  obtain ⟨slots,cpl,ticks,nic,steps,cursor,user,ram,accepted,outputs⟩ := states k le
  refine ⟨slots,cpl,ticks,nic,steps,cursor,user,ram,
    fun a ha => accepted a (live p boot left lc ha),?_⟩
  intro lt
  rw [left.obs (cov.mono lt),right.obs (pair.1.mono lt)]
  exact outputs lt

end Kernel.Proofs.Refinement
