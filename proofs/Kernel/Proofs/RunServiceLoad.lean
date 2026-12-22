import Kernel.Proofs.RunServiceUser
import Kernel.Proofs.NetRunLoadPlan
import Kernel.Proofs.RunServiceRefill

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.NicAdmin (LoadCheck)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h t : Nat} {o : StepObs}
  {live : List RxCompletion} {c : RxCompletion} {m : Ram}

theorem load_frame (edge : Edge e sig k x y o) (hit : LoadCheck w e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    Frame inBSS x.cpu.external y.cpu.external := by
  obtain ⟨r,ret,fr⟩ := cpu_frame (D := inBSS) hit.replays (by
    intro p v mem hp
    have saved := hit.stores p v mem
    rw [InterruptFrame.inside] at saved
    unfold inBSS at hp
    omega)
  obtain ⟨_,_,eq,_,_,_,_,service,_⟩ := cpu_retirement edge
  rw [Option.some.inj (eq.symm.trans ret),(raised_fields _ _).1] at service
  refine fr.trans (service.mono ?_)
  intro p kernel
  unfold inBSS at kernel
  rintro (hd | hb)
  · rw [dma] at hd
    have lo : 0x1600000 ≤ p.toNat := hd.1
    omega
  · have lo := Nat.le_trans x.nic.cfg.inPciHole.1 hb.1
    change 0xa8000000 ≤ p.toNat at lo
    omega

theorem Scheduled.loadFrame (a : Scheduled e sig b k x)
    (path : Span e sig (LoadCheck w e sig) k x j y) :
    Frame inBSS x.cpu.external y.cpu.external := by
  have both := path.fold (fun _ u => u.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    Frame inBSS x.cpu.external u.cpu.external)
    ⟨a.dma,.refl _⟩ fun _ _ _ _ pre edge hit =>
      ⟨by rw [edge.timing.2.2.1,pre.1],pre.2.trans (load_frame edge hit pre.1)⟩
  exact both.2

theorem Active.loadInputs (a : Active e sig b h live k x)
    (path : Span e sig (LoadCheck w e sig) k x j y) :
    Frame DmaRun.InputByte x.cpu.external y.cpu.external := by
  have both := path.fold (fun i u => Active e sig b h live i u ∧
      Frame DmaRun.InputByte x.cpu.external u.cpu.external) ⟨a,.refl _⟩ (by
    rintro _ _ _ _ ⟨pre,fr⟩ edge hit
    obtain ⟨r,ret,cpu⟩ := cpu_frame (D := DmaRun.InputByte) hit.replays (by
      intro p v mem hp
      have saved := hit.stores p v mem
      rw [InterruptFrame.inside] at saved
      unfold DmaRun.InputByte at hp
      omega)
    exact ⟨(pre.edge edge hit.preserves).1,
      (fr.trans cpu).trans (pre.scheduled.inputs edge ret (pre.stepTargets edge hit.preserves))⟩)
  exact both.2

omit [Kernel.Proofs.NetworkConfig] in
theorem counter_bss {p : Addr} (hp : CounterBytes p) : inBSS p := by
  unfold CounterBytes Window at hp
  unfold inBSS
  omega

theorem Words.load (words : Words x.cpu.external h t) (a : Scheduled e sig b k x)
    (path : Span e sig (LoadCheck w e sig) k x j y) : Words y.cpu.external h t :=
  words.frame ((a.loadFrame path).mono fun _ hp => counter_bss hp)

theorem Resident.load (a : Resident e sig b h k x)
    (path : Span e sig (LoadCheck w e sig) k x j y) : Resident e sig b h j y := by
  have fr := a.toScheduled.loadFrame path
  apply a.through (path.map fun _ _ _ _ _ hit => hit.preserves)
  · exact fr.mono fun _ hp => counter_bss hp
  · intro down
    exact (MacLog.flag_frame fun i => fr _ (MacLog.flag_bss i)).trans down

theorem Refill.load (a : Refill e sig b h c live m k x)
    (path : Span e sig (LoadCheck w e sig) k x j y) :
    Refill e sig b h c live m j y ∧ Frame (Held c) x.cpu.external y.cpu.external := by
  have before : Reading e sig b h c live k x := a.active
  obtain ⟨after,held⟩ := before.through (path.map fun _ _ _ _ _ hit => hit.preserves)
  have inputs := before.loadInputs path
  exact ⟨⟨after,a.sq.trans (inputs.mono fun _ hp => .inr (.inr (.inl hp)))⟩,
    held c List.mem_cons_self⟩

end Kernel.Proofs.Direct.RunService
