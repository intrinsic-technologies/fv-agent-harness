import Kernel.Proofs.ServiceTailActive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {t : BusCpu}
  {cfg : Ena.Config} {m : Ram}

def ResponsesFit (w : InitialWorld) (cfg : Ena.Config) : Prop :=
  ∀ p, cfg.dma.contains p → NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p

omit [Kernel.Proofs.NetworkConfig] in
theorem responses_fit (eq : cfg.dma = c6iMetalLayout.nicDma) : ResponsesFit w cfg := by
  intro p hp
  rw [eq] at hp
  exact hp

structure Precise (w : InitialWorld) (b : PlatformState) : Prop where
  dma : ResponsesFit w b.nic.cfg
  ready : Shadow.Ready b.nic.cfg b.nic.dev b.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Precise.raise (h : Precise w b) (x : Option AsyncSignal) :
    Precise w (raiseSignal x b) := by
  rcases x with _ | (_ | _) <;> exact ⟨h.dma,h.ready⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Bar.backed {f : Nat → UInt8} (h : Bar cfg m f) {off : Nat}
    (hi : off + 4 ≤ barSize) : Shadow.Backed cfg m off := by
  intro i lt
  rw [Shadow.atByte,Nat.add_assoc,h _ (by omega)]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Cold.correct (cold : Cold w b) :
    Shadow.Correct b.nic.cfg b.nic.dev b.cpu.external := by
  obtain ⟨cap,sts,tail⟩ := registers cold.image
  have coh := (cold.image.backed (off := Reg.acqTail) (by decide)).coherent
  rw [cold.idle]
  obtain ⟨ver,ctrl⟩ := versions cold.image
  exact ⟨⟨no_events cold.image,⟨cap,sts,ver,ctrl⟩,coh.safe,tail⟩,tail⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Shadow.Correct.tail (hw : valid w)
    (h : Shadow.Correct b.nic.cfg b.nic.dev b.cpu.external) : Tail w b := by
  have hb := (bar_base b.nic.cfg).trans (nic_addr hw).symm
  unfold Tail
  rw [← hb]
  exact h.cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem Cold.live (cold : Cold w b) (hw : valid w) : Tail w b ∧ Precise w b :=
  ⟨cold.correct.tail hw,responses_fit cold.dma,cold.correct.ready⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem cold_tail (hw : valid w) (cold : Cold w b) : Tail w b := (cold.live hw).1

omit [Kernel.Proofs.NetworkConfig] in
theorem cold_precise (hw : valid w) (cold : Cold w b) : Precise w b := (cold.live hw).2

omit [Kernel.Proofs.NetworkConfig] in
theorem precise_mmio_poll (h : Precise w b)
    (cpu : Frame (PollByte b.nic.cfg) b.cpu.external t.external.ram) :
    (complete e b t).2.mmioWrites = [] := (h.ready.frame cpu).events

omit [Kernel.Proofs.NetworkConfig] in
theorem precise_mmio (hw : valid w) (h : Precise w b)
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram) :
    (complete e b t).2.mmioWrites = [] :=
  precise_mmio_poll h ((bar_support hw b.nic.cfg cpu).mono (poll_bar _))

omit [Kernel.Proofs.NetworkConfig] in
theorem precise_service (hw : valid w) (dma : ResponsesFit w b.nic.cfg)
    (ready : Shadow.Ready b.nic.cfg b.nic.dev t.external.ram) :
    let c := (complete e b t).1
    Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) t.external.ram c.cpu.external ∧
    Tail w c ∧ Precise w c := by
  have out := ready.service_full (e.nicInput b.stepNum) (e.rxFrames b.stepNum)
  have outside := ena_frame b.nic.cfg b.nic.dev t.external.ram (e.rxFrames b.stepNum)
    (e.nicInput b.stepNum)
  have correct : Shadow.Correct (complete e b t).1.nic.cfg (complete e b t).1.nic.dev
      (complete e b t).1.cpu.external := out.2
  refine ⟨?_,correct.tail hw,dma,correct.ready⟩
  intro p hp
  by_cases bar : b.nic.cfg.bar0Range.contains p
  · exact out.1 p bar
  · exact outside p (fun writable => hp (dma p (writable.resolve_right bar)))

omit [Kernel.Proofs.NetworkConfig] in
theorem precise_poll (hw : valid w) (h : Precise w b)
    (cpu : Frame (PollByte b.nic.cfg) b.cpu.external t.external.ram) :
    let c := (complete e b t).1
    Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) t.external.ram c.cpu.external ∧
    Tail w c ∧ Precise w c :=
  precise_service hw h.dma (h.ready.frame cpu)

omit [Kernel.Proofs.NetworkConfig] in
theorem precise (hw : valid w) (h : Precise w b)
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram) :
    let c := (complete e b t).1
    Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) t.external.ram c.cpu.external ∧
    Tail w c ∧ Precise w c :=
  precise_poll hw h ((bar_support hw b.nic.cfg cpu).mono (poll_bar _))

end Kernel.Proofs.Direct.Service
