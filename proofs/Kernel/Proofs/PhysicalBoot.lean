import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.PhysicalIngress
import Kernel.Proofs.PhysicalPublished
import Kernel.Proofs.Checked.BootConsole
import Kernel.Proofs.Checked.MacAdoption
import Kernel.Proofs.Checked.Preparation
import Kernel.Proofs.Checked.StartupPageConfinement

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Refinement
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.PageTable Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PinnedKernel
open Kernel.Proofs.Direct.PhysicalBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
private theorem replayOther {x y : PlatformState} {f : PlatformEnv} {ram : Ram}
    (card : x.nic = y.nic) (frame : e.rxFrames x.stepNum = f.rxFrames y.stepNum)
    (input : e.nicInput x.stepNum = f.nicInput y.stepNum)
    (replay : Direct.DmaRun.Replay y.nic.cfg y.nic.dev ram
      (f.rxFrames y.stepNum) (f.nicInput y.stepNum))
    (ret : retiredMemory e x = some ram) :
    Platform.step e x = Checked.Platform.step e x := by
  apply Direct.DmaRun.Replay.step_eq _ ret
  rw [card,frame,input]
  exact replay

private theorem joinReal {s : GrubBoot.State} (p : Replays)
    (h : Checked.GrubBoot.Joins Kernel.Proofs.selectedKernel w e s) :
    GrubBoot.Joins Kernel.Proofs.selectedKernel w e s := by
  obtain ⟨hw,pc,bars,command,tail,m,dev,suffix,he,hm,hd,sim⟩ := h
  refine ⟨hw,pc,bars,command,tail,m,dev,suffix,he,hm,hd,?_⟩
  let start : PlatformState := {
    cpu := {s.cpu with external := dev.ram}
    nic := dev.nic
    tsc := e.clock.sample s.index
    stepNum := s.index }
  have boot : Booted Kernel.Proofs.selectedKernel w tail m := ⟨hw,he,hm⟩
  dsimp only
  intro signals k cov
  let rest := shiftSchedule s.index signals
  have right : Match tail rest m := p.matchRun boot
  have left : Match e rest start := by
    apply Match.of_steps
    intro j next
    obtain ⟨_,idx,_,_,card,_,_,_,_,effect⟩ := sim signals j (next.mono (Nat.le_succ _))
    obtain ⟨_,_,_,a,r,ra,rr,mem⟩ := effect next
    have replay := p boot (sim signals (j+1) next).1.1 rr mem
    let x := Checked.Execution.steppedWith e rest start j
    let y := Checked.Execution.steppedWith tail rest m j
    have nic : x.nic = y.nic := by
      change (raiseSignal (rest j) (Checked.Execution.traceWith e rest start j)).nic =
        (raiseSignal (rest j) (Checked.Execution.traceWith tail rest m j)).nic
      cases rest j <;> exact card
    have index : x.stepNum = s.index + y.stepNum := by
      change (raiseSignal (rest j) (Checked.Execution.traceWith e rest start j)).stepNum =
        s.index + (raiseSignal (rest j) (Checked.Execution.traceWith tail rest m j)).stepNum
      cases rest j <;> exact idx
    have fields := ((GrubBoot.suffix_iff_pointwise e tail s).mp suffix).2.2.2.2 y.stepNum
    have frame : e.rxFrames x.stepNum = tail.rxFrames y.stepNum := by
      rw [index,fields.2.1]
    have input : e.nicInput x.stepNum = tail.nicInput y.stepNum := by
      rw [index,fields.2.2.2]
    exact replayOther nic frame input replay ra
  obtain ⟨matched,idx,ticks,cursor,card,events,cpu,mem,outside,effect⟩ :=
    sim signals k (left.covered.mp cov)
  have bound := left.boundaryOfChecked right cov matched
  rw [left.state cov, right.state bound.1]
  refine ⟨bound,idx,ticks,cursor,card,events,cpu,mem,outside,?_⟩
  intro next
  have refNext := left.covered.mp next
  have modelNext := right.covered.mpr (sim signals (k+1) refNext).1.1
  obtain ⟨obs,stores,mmio,_⟩ := effect refNext
  rw [left.obs next,right.obs modelNext,left.stepped cov,right.stepped bound.1]
  exact ⟨obs,stores,mmio⟩

theorem Replays.boot (p : Replays) (h : Checked.selectedBootPreparation) :
    selectedBootPreparation := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro w e l hw cpu valid env start loader contract
  obtain ⟨all,supported,unsupported⟩ := h.2.2.2 w e l hw cpu valid env start loader contract
  refine ⟨?_,?_,unsupported⟩
  · intro sig n
    obtain ⟨s,reach,cpl,text,mem,arrive,halt⟩ := all sig n
    refine ⟨s,reach,cpl,text,mem,?_,halt⟩
    intro pc
    obtain ⟨ok,scrub,join⟩ := arrive pc
    exact ⟨ok,scrub,joinReal p join⟩
  · intro ok
    obtain ⟨n,s,reach,mem,scrub,join⟩ := supported ok
    exact ⟨n,s,reach,mem,scrub,joinReal p join⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem nic_off_key (hw : w.Valid) (a : BitVec 64)
    (hit : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w a) : ¬ privatePage.contains a := by
  intro key
  have low : enaBarEnd ≤ privatePage.base.toNat := by decide
  have high : Kernel.Spec.Layout.c6iMetalLayout.nicDma.base.toNat +
      Kernel.Spec.Layout.c6iMetalLayout.nicDma.size ≤ enaBarEnd := by decide
  have endBar := hw.nicMmioBaseValid.2.2
  have bound := key.1
  rcases hit with dma | bar
  · exact (Nat.not_lt_of_ge (Nat.le_trans high (Nat.le_trans low bound))) dma.2
  · exact (Nat.not_lt_of_ge (Nat.le_trans endBar (Nat.le_trans low bound))) bar.2

private theorem otherSlot (p : Replays) (boot : Booted Kernel.Proofs.selectedKernel w e b)
    (cov : Checked.Execution.CoveredPrefix e sig b (k + 1))
    (checked : Checked.OtherSlotStep e (Checked.Execution.steppedWith e sig b k)) :
    OtherSlotStep e (Checked.Execution.steppedWith e sig b k) := by
  intro i active ne m back same
  obtain ⟨pair,a,r,ra,rr,mem⟩ := checked i active ne m back same
  have replay := p (other := a) boot cov ra (fun _ _ => rfl)
  have replay' := p (other := r) boot cov ra
    (fun q hq => (mem q (nic_off_key boot.1.1 q hq)).symm)
  let x := Checked.Execution.steppedWith e sig b k
  let y := {x with cpu := {x.cpu with external := m}}
  have alt : Platform.step e y = Checked.Platform.step e y :=
    replayOther (x := y) (y := x) (f := e) rfl rfl rfl replay' rr
  rw [replay.step_eq ra,alt]
  exact pair

omit [Kernel.Proofs.NetworkConfig] in
private theorem first (run : Match e sig b) (cov : CoveredPrefix e sig b k) :
    FirstUser (traceWith e sig b) k ↔ Checked.FirstUser (Checked.Execution.traceWith e sig b) k := by
  unfold FirstUser Checked.FirstUser
  rw [run.state cov]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h j lt
    rw [← run.state (cov.mono (Nat.le_of_lt lt))]
    exact h j lt
  · intro h j lt
    rw [run.state (cov.mono (Nat.le_of_lt lt))]
    exact h j lt

theorem Replays.startupPageConfinement (p : Replays) (h : Checked.selectedStartupPageConfinement) :
    selectedStartupPageConfinement := by
  refine ⟨h.1,?_⟩
  intro w e b boot sig n cov
  have run : Match e sig b := p.matchRun boot
  obtain ⟨mapping,after,enter⟩ := h.2 w e b boot sig n (run.covered.mp cov)
  dsimp only
  rw [run.state cov]
  refine ⟨mapping,?_,?_⟩
  · rintro ⟨j,le,user⟩
    rw [run.state (cov.mono le)] at user
    obtain ⟨zero,gap,step⟩ := after ⟨j,le,user⟩
    rw [run.stepped cov]
    exact ⟨zero,gap,fun next => otherSlot p boot (run.covered.mp next)
      (step (run.covered.mp next))⟩
  · intro here
    obtain ⟨stack,slot,mapped,all,online,status,page⟩ :=
      enter ((first run cov).mp here)
    refine ⟨?_,slot,mapped,all,online,published
      (fun _ le => (run.state (cov.mono le)).symm)
      (fun _ lt => (run.obs (cov.mono lt)).symm) status,page⟩
    · intro j lt quiet
      unfold NmiDeliveredAt at quiet
      have le := cov.mono (Nat.le_of_lt lt)
      rw [run.state le,run.state (cov.mono lt)] at quiet
      rw [run.stepped le,run.state le]
      exact stack j lt quiet

theorem Replays.console (p : Replays) (h : Checked.selectedBootConsolePolicy) :
    selectedBootConsolePolicy := by
  refine ⟨h.1,?_⟩
  intro w e b boot sig n cov
  have run : Match e sig b := p.matchRun boot
  exact consoleStep (fun _ le => (run.state (cov.mono le)).symm)
    (fun _ lt => (run.obs (cov.mono lt)).symm)
    (fun next => ⟨run.covered.mp next,(run.obs next).symm⟩)
    (h.2 w e b boot sig n (run.covered.mp cov))

theorem Replays.mac (p : Replays) (h : Checked.selectedMacAdoption) :
    selectedMacAdoption := by
  obtain ⟨image,addr,inside,disjoint,proof⟩ := h
  refine ⟨image,addr,inside,disjoint,?_⟩
  intro w e b boot
  obtain ⟨init,rule⟩ := proof w e b boot
  refine ⟨init,?_⟩
  intro sig n cov
  have run : Match e sig b := p.matchRun boot
  obtain ⟨bytes,locked,each,active⟩ := rule sig n (run.covered.mp cov)
  have log : prefixEvents (fun j => storesAt e (steppedWith e sig b j)) n =
      prefixEvents (fun j => storesAt e (Checked.Execution.steppedWith e sig b j)) n :=
    prefix_eq fun j lt => congrArg (storesAt e) (run.stepped (cov.mono (Nat.le_of_lt lt)))
  dsimp only
  rw [run.state cov, run.stepped cov, log]
  have activity :
      (nicActive (Checked.Execution.traceWith e sig b n) {} ∨
        (CoveredPrefix e sig b (n+1) ∧
          (nicActive (Checked.Execution.traceWith e sig b n) (obsWith e sig b n) ∨
            nicActive (traceWith e sig b (n+1)) (obsWith e sig b n)))) →
      (nicActive (Checked.Execution.traceWith e sig b n) {} ∨
        (Checked.Execution.CoveredPrefix e sig b (n+1) ∧
          (nicActive (Checked.Execution.traceWith e sig b n) (Checked.Execution.obsWith e sig b n) ∨
            nicActive (Checked.Execution.traceWith e sig b (n+1)) (Checked.Execution.obsWith e sig b n)))) := by
    rintro (a | ⟨next,a⟩)
    · exact .inl a
    · rw [run.state next,run.obs next] at a
      exact .inr ⟨run.covered.mp next,a⟩
  refine ⟨bytes,fun next => locked (run.covered.mp next),?_,fun a => active (activity a)⟩
  intro i
  obtain ⟨writes,store,used⟩ := each i
  refine ⟨writes,?_,fun a => used (activity a)⟩
  intro next v mem
  obtain ⟨ring,valid,⟨j,lt,reported,head⟩,pre⟩ := store (run.covered.mp next) v mem
  refine ⟨ring,valid,⟨j,lt,?_⟩,?_⟩
  · rw [run.state (cov.mono lt),run.state (cov.mono (Nat.le_of_lt lt))]
    exact ⟨reported,head⟩
  · intro j le
    rw [run.state (cov.mono le)]
    exact pre j le

end Kernel.Proofs.Refinement
