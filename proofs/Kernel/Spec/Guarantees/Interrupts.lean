import Kernel.Spec.Guarantees.NmiFrame

namespace Kernel.Spec.Guarantees

open X86 X86.Machine X86.Helpers Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement

def NmiDeliveredAt (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState)
    (k : Nat) : Prop :=
  (traceWith env sig b₀ k).cpu.Event_Blocked.NMI_BLOCKED = false ∧
  (traceWith env sig b₀ (k + 1)).cpu.Event_Blocked.NMI_BLOCKED = true

def NmiOnStackAt (prof : InterruptProfile) (env : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (k : Nat) : Prop :=
  prof.nmiStack.contains (regRsp (traceWith env sig b₀ (k + 1)).cpu)

def InterruptSafety (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv),
    w.ValidFor art.layout art.netCfg →
    EnvValid art.layout env →
    ∃ b₀, bootState art w env = some b₀ ∧
      ∀ (sig : SignalSchedule),
        BoundarySafety env sig b₀ ∧
        (∀ k : Nat, CoveredPrefix env sig b₀ k →
          (traceWith env sig b₀ k).cpu.CPL = 0 →
          Ring0StepSafe env (steppedWith env sig b₀ k))

theorem InterruptSafety.boundary {art : KernelArtifact} (h : InterruptSafety art)
    {w : InitialWorld} {env : PlatformEnv} {b : PlatformState} (hb : Booted art w env b)
    (sig : SignalSchedule) : BoundarySafety env sig b := by
  obtain ⟨b', hboot, hall⟩ := h w env hb.1 hb.2.1
  have he := Option.some.inj (hboot.symm.trans hb.2.2)
  exact he ▸ (hall sig).1

def InterruptMasking (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ k → interruptFlag (traceWith env sig b₀ k).cpu = 0#1

def NmiOnOwnStack (art : KernelArtifact) (prof : InterruptProfile) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ (k + 1) →
      NmiDeliveredAt env sig b₀ k →
      NmiOnStackAt prof env sig b₀ k

/-- `KernelLinkMap.pinned.nmiIretqPc` is the `IRETQ` at `0x207290`. -/
def NmiReturns (art : KernelArtifact) (prof : InterruptProfile) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ (k + 1) →
      let s := traceWith env sig b₀
      let o := obsWith env sig b₀
      let b := s k
      let d := s (k + 1)
      NmiDeliveredAt env sig b₀ k →
      ∃ j : Nat, 0 < j ∧ j ≤ prof.maxNmiSteps ∧ CoveredPrefix env sig b₀ (k + j) ∧
        let c := s (k + j)
        CpuNicQuiet (o k) ∧ (o k).uartWrites = [] ∧
        CpuNoMmioReads w env (steppedWith env sig b₀ k) ∧
        ((storesAt env (steppedWith env sig b₀ k)).map Prod.fst).Perm (nmiFrameAddresses prof) ∧
        regRsp d.cpu = BitVec.ofNat 64 (prof.nmiStack.base.toNat + prof.nmiStack.size - 40) ∧
        d.cpu.RIP = KernelLinkMap.pinned.nmiIretqPc ∧
        NmiSavedFrameAt prof b.cpu d.cpu.external ∧
        (∀ t, k < t → t < k + j →
          storesAt env (steppedWith env sig b₀ t) = [] ∧
          CpuNicQuiet (o t) ∧ (o t).uartWrites = [] ∧
          CpuNoMmioReads w env (steppedWith env sig b₀ t)) ∧
        c.cpu.Event_Blocked.NMI_BLOCKED = false ∧
        ResumesAs b.cpu c.cpu ∧
        ∀ pa : BitVec 64,
          ¬ NmiFrameBytes prof pa →
          ¬ NicAsyncDmaMemory art w pa →
          PhysicalMemory.read c.cpu.external pa = PhysicalMemory.read b.cpu.external pa

theorem nmiReturns_at_two {art : KernelArtifact} {prof : InterruptProfile}
    (hmax : prof.maxNmiSteps = 2) (hret : NmiReturns art prof)
    {w : InitialWorld} {env : PlatformEnv} {sig : SignalSchedule} {b₀ : PlatformState}
    (hb : Booted art w env b₀) {k : Nat} (hc : CoveredPrefix env sig b₀ (k + 1))
    (hdel : NmiDeliveredAt env sig b₀ k) :
    let s := traceWith env sig b₀
    let o := obsWith env sig b₀
    let b := s k
    let d := s (k + 1)
    let c := s (k + 2)
    CoveredPrefix env sig b₀ (k + 2) ∧
    CpuNicQuiet (o k) ∧ (o k).uartWrites = [] ∧
    CpuNoMmioReads w env (steppedWith env sig b₀ k) ∧
    ((storesAt env (steppedWith env sig b₀ k)).map Prod.fst).Perm (nmiFrameAddresses prof) ∧
    regRsp d.cpu = BitVec.ofNat 64 (prof.nmiStack.base.toNat + prof.nmiStack.size - 40) ∧
    d.cpu.RIP = KernelLinkMap.pinned.nmiIretqPc ∧
    NmiSavedFrameAt prof b.cpu d.cpu.external ∧
    (storesAt env (steppedWith env sig b₀ (k + 1)) = [] ∧
      CpuNicQuiet (o (k + 1)) ∧ (o (k + 1)).uartWrites = [] ∧
      CpuNoMmioReads w env (steppedWith env sig b₀ (k + 1))) ∧
    c.cpu.Event_Blocked.NMI_BLOCKED = false ∧
    ResumesAs b.cpu c.cpu ∧
    ∀ pa : BitVec 64,
      ¬ NmiFrameBytes prof pa →
      ¬ NicAsyncDmaMemory art w pa →
      PhysicalMemory.read c.cpu.external pa = PhysicalMemory.read b.cpu.external pa := by
  obtain ⟨j, hpos, hle, hcovered, hq0, hu0, hnr0, hperm0, hrsp1, hrip1, hframe1, hretSteps, hblk, hres, hram⟩ :=
    hret w env sig b₀ hb k hc hdel
  rw [hmax] at hle
  have hj : j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl
  · exfalso
    have h1 := hdel.2
    rw [h1] at hblk
    exact Bool.noConfusion hblk
  · exact ⟨hcovered, hq0, hu0, hnr0, hperm0, hrsp1, hrip1, hframe1,
      hretSteps (k + 1) (by omega) (by omega), hblk, hres, hram⟩

/-- Not claimed: progress during an unending NMI flood, preemption fairness or freedom from
user-level starvation between slots, or forward application progress of any user process rather
than looping or blocking in idle poll. -/
def FiniteNmiProgress (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    (∃ N : Nat, ∀ k ≥ N, sig k ≠ some .nmi) →
    (∃ k : Nat, CoveredPrefix env sig b₀ k ∧
      (traceWith env sig b₀ k).cpu.CPL = 3 ∧
      art.layout.activeSlotOfCR3 (traceWith env sig b₀ k).cpu.CR3 = some 0) ∧
    ((∀ n, CoveredPrefix env sig b₀ n) → ∀ k : Nat,
      (∃ t, k ≤ t ∧
        (traceWith env sig b₀ t).cpu.CPL = 3 ∧
        (art.layout.activeSlotOfCR3 (traceWith env sig b₀ t).cpu.CR3).isSome) ∨
      (∀ horizon : Nat, ∃ t, horizon < t ∧
        (traceWith env sig b₀ t).cpu.CPL = 0 ∧
        (traceWith env sig b₀ t).cpu.RIP = art.idlePollRip))

end Kernel.Spec.Guarantees
