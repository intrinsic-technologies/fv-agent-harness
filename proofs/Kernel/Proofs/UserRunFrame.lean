import Kernel.Proofs.RunSecurity
import Kernel.Proofs.SlotMap
import Kernel.Proofs.DescriptorsTables
import Kernel.Proofs.BootPTInstall

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k : Nat} {c : PlatformState} {i j : Fin 16} {t : BusCpu} {p : Addr}

theorem gate_text (gate : KernelGate Kernel.Spec.PinnedKernel.pinnedKernel p) : inText p := by
  rcases gate with rfl | ⟨v,rfl⟩
  · unfold inText
    decide
  · have all : ∀ u : Fin 32, inText (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries u) := by
      unfold inText
      decide
    exact all v

def Away (i : Fin 16) (p : Addr) : Prop :=
  ¬ (c6iMetalLayout.slotRange i).contains p ∧ ¬ TrapFrameBytes c6iMetalLayout p ∧
    ¬ NmiFrameBytes awsInterruptProfile p

private theorem low_frames (hit : TrapFrameBytes c6iMetalLayout p ∨
    NmiFrameBytes awsInterruptProfile p) :
    0x1208000 ≤ p.toNat ∧ p.toNat < 0x1240000 := by
  change ((0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
          (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000)) ∨
          (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000) at hit
  omega

private theorem away_of (slot : ¬ (c6iMetalLayout.slotRange i).contains p)
    (stack : p.toNat < 0x1208000 ∨ 0x1240000 ≤ p.toNat) : Away i p :=
  ⟨slot,fun h => by have := low_frames (.inl h); omega,
    fun h => by have := low_frames (.inr h); omega⟩

private theorem below_slot (lo : p.toNat < 47 * 2^30) :
    ¬ (c6iMetalLayout.slotRange i).contains p := by
  intro h
  exact Nat.not_lt.mpr (Nat.le_trans (c6iMetalLayout_slotBounds i).1 h.1) lo

theorem nic_away (hw : valid w) (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) : Away i p := by
  have := nic_bound hw hp
  exact away_of (nic_outside_slot hw hp i) (by omega)

theorem fixed_away (hw : valid w) (hp : Fixed w p) : Away i p := by
  rcases hp with code | key | absent
  · unfold imm inText inRO at code
    exact away_of (below_slot (by omega)) (by omega)
  · have := (payload_iff hw _ _).mp key
    have size := (key_length hw).2.1
    exact away_of (below_slot (by omega)) (by omega)
  · have boot : ¬ (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000) :=
      fun h => absent (.inr (.inl h))
    exact away_of (fun h => absent (.inr (.inr (.inr (.inr (.inl ⟨i,h⟩)))))) (by omega)

private theorem unraise {s : Option AsyncSignal}
    (sys : SystemRegistersEq (raiseSignal s c).cpu {t with external := t.external.ram}) :
    SystemRegistersEq c.cpu {t with external := t.external.ram} := by
  rcases s with _ | (_ | _) <;> exact sys

theorem ordinaryWrites (hw : valid w)
    (sys : SystemRegistersEq (raiseSignal (sig k) c).cpu {t with external := t.external.ram})
    (landing :
      (t.CPL = 3 ∧ Frame (fun p => ¬ (c6iMetalLayout.slotRange i).contains p)
        (raiseSignal (sig k) c).cpu.external t.external.ram) ∨
      (t.CPL = 0 ∧ KernelGate Kernel.Spec.PinnedKernel.pinnedKernel t.RIP ∧
        Frame (fun p => ¬ (c6iMetalLayout.slotRange i).contains p ∧ ¬ TrapFrameBytes c6iMetalLayout p)
          (raiseSignal (sig k) c).cpu.external t.external.ram)) :
    Writes w awsInterruptProfile sig k c i t := by
  rw [(raised_fields (sig k) c).2.2.2.2.1] at landing
  rcases landing with ⟨user,h⟩ | ⟨kernel,gate,h⟩
  · exact ⟨unraise sys,h.mono fun _ hp => nic_outside_slot hw hp i,.inl ⟨user,h⟩⟩
  · refine ⟨unraise sys,h.mono ?_,.inr ⟨kernel,gate,h.mono fun _ hp => ⟨hp.1,hp.2.1⟩⟩⟩
    intro p hp
    have away : Away i p := nic_away hw hp
    exact ⟨away.1,away.2.1⟩

theorem cpu_frame (wr : Writes w awsInterruptProfile sig k c i t) :
    Frame (Away i) c.cpu.external t.external.ram := by
  rcases wr.control with ⟨_,h⟩ | ⟨_,_,h⟩
  · exact h.mono fun _ hp => hp.1
  · exact h.mono fun _ hp => ⟨hp.1,hp.2.1,fun nmi => hp.2.2 nmi.2.2⟩

theorem preserved (hw : valid w) (wr : Writes w awsInterruptProfile sig k c i t)
    (masked : BitVec.extractLsb' 9 1 t.RFLAGS = 0#1) : Preserved w c t := by
  refine ⟨(cpu_frame wr).mono fun _ hp => fixed_away hw hp,?_,masked⟩
  intro kernel
  rcases wr.control with ⟨user,_⟩ | ⟨_,gate,_⟩
  · rw [kernel] at user
    contradiction
  · exact gate_text gate

def Stable (i : Fin 16) (p : Addr) : Prop :=
  c6iMetalLayout.kernelCode.contains p ∨ Descriptors.Area p ∨ BootPT.area p ∨
  c6iMetalLayout.ramfsPool.contains p ∨ ∃ j : Fin 16, j ≠ i ∧ (c6iMetalLayout.slotRange j).contains p

theorem stable_away (hw : valid w) (hp : Stable i p) : Away i p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have exclude (band : p.toNat < 0x1600000 ∨
      (0x1a00000 ≤ p.toNat ∧ p.toNat < 0xa8000000) ∨ 0x100000000 ≤ p.toNat) :
      ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    intro h
    have := nic_bound hw h
    omega
  rcases hp with code | desc | table | pool | ⟨j,ne,slot⟩
  · change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000 at code
    exact ⟨away_of (below_slot (by omega)) (by omega),exclude (by omega)⟩
  · unfold Descriptors.Area at desc
    exact ⟨away_of (below_slot (by omega)) (by omega),exclude (by omega)⟩
  · unfold BootPT.area at table
    exact ⟨away_of (below_slot (by omega)) (by omega),exclude (by omega)⟩
  · change 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 at pool
    exact ⟨away_of (below_slot pool.2) (by omega),exclude (by omega)⟩
  · have high := Nat.le_trans (c6iMetalLayout_slotBounds j).1 slot.1
    refine ⟨away_of ?_ (by omega),exclude (by omega)⟩
    intro overlap
    have dis := c6iMetalLayout_valid.slotsPairwiseDisjoint j i ne
    change (c6iMetalLayout.slotRange i).contains p at overlap
    change (c6iMetalLayout.slotRange j).contains p at slot
    unfold PhysRange.disjoint at dis
    unfold PhysRange.contains at overlap slot
    omega

theorem stable (hw : valid w) (wr : Writes w awsInterruptProfile sig k c i t)
    (ht : BusStep e (raiseSignal (sig k) c) t)
    (dma : c.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : c.nic.cfg.mmioBase = w.nicMmioBase) :
    Frame (Stable i) c.cpu.external (complete e (raiseSignal (sig k) c) t).1.cpu.external := by
  have eq := congrArg NicState.cfg (raised_fields (sig k) c).1
  exact ((cpu_frame wr).mono fun _ hp => (stable_away hw hp).1).trans
    (device_frame_on ht.retire ht.ram (eq.symm ▸ dma) (eq.symm ▸ bar)
      fun _ hp => (stable_away hw hp).2)

theorem next_active (wr : Writes w awsInterruptProfile sig k c i t)
    (active : c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some i) :
    c6iMetalLayout.activeSlotOfCR3 (complete e (raiseSignal (sig k) c) t).1.cpu.CR3 = some i := by
  change c6iMetalLayout.activeSlotOfCR3 t.CR3 = some i
  rw [show t.CR3 = c.cpu.CR3 from wr.system.2.1,active]

theorem tables {m n : Ram} (hf : Frame (Stable i) m n) (j : Fin 16) :
    Frame (c6iMetalLayout.slotTables j).contains m n := by
  apply hf.mono
  intro p hp
  have bounds := c6iMetalLayout_slotTables.2.2.2.2.1 j
  change 0x1a00000 ≤ (c6iMetalLayout.slotPml4 j).toNat ∧
    (c6iMetalLayout.slotPml4 j).toNat + slotPtStride ≤ 0x2090000 at bounds
  change (c6iMetalLayout.slotPml4 j).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotPml4 j).toNat + slotPtStride at hp
  exact .inr (.inr (.inl (by unfold BootPT.area; omega)))

theorem mappings {d : PlatformState} (hf : Frame (Stable i) c.cpu.external d.cpu.external)
    (h : SlotMap.Holds c.cpu.external j) :
    SlotMap.Holds d.cpu.external j ∧ userMappingsConfined d j ∧
      ∀ a b x y, walkUserIndices d.cpu.external (c6iMetalLayout.slotPml4 j) a b x y =
        walkUserIndices c.cpu.external (c6iMetalLayout.slotPml4 j) a b x y :=
  let f := tables hf j
  ⟨h.frame f,(h.frame f).confined,h.walk_frame f⟩

end Kernel.Proofs.Direct.UserRun
