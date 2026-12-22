import Kernel.Proofs.RunSecurityRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunSecurity
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Writes (w : InitialWorld) (prof : InterruptProfile) (sig : SignalSchedule)
    (k : Nat) (c : PlatformState) (i : Fin 16) (t : BusCpu) : Prop where
  system : SystemRegistersEq c.cpu { t with external := t.external.ram }
  nic : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) c.cpu.external t.external.ram
  control :
    (t.CPL = 3 ∧ Frame (fun p => ¬ (c6iMetalLayout.slotRange i).contains p)
      c.cpu.external t.external.ram) ∨
    (t.CPL = 0 ∧ KernelGate Kernel.Spec.PinnedKernel.pinnedKernel t.RIP ∧
      Frame (fun p => ¬ (c6iMetalLayout.slotRange i).contains p ∧ ¬ TrapFrameBytes c6iMetalLayout p ∧
        ¬ ((c.cpu.Event_Blocked.NMI_BLOCKED = false ∧ t.Event_Blocked.NMI_BLOCKED = true) ∧
          (∃ j ≤ k, sig j = some .nmi) ∧ NmiFrameBytes prof p))
        c.cpu.external t.external.ram)

structure DmaChange (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a : PlatformState) (m : Ram) : Prop where
  backing : SameBacking m a.cpu.external
  owed : Kernel.Proofs.Checked.Tx.preserveOwed KernelLinkMap.pinned pin w
    (traceWith e sig b) (obsWith e sig b) k m
  destroy : Tx.preserveOwedDestroy KernelLinkMap.pinned
    (traceWith e sig b) (obsWith e sig b) k m
  outside : AgreeOutside c6iMetalLayout.nicDma.contains m a.cpu.external

structure DeviceRule (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a : PlatformState) : Prop where
  locality : LocalService w e a a.cpu.external
  journal : JournalLaw w e a (traceWith e sig b) (obsWith e sig b) k
  dma : ∀ {m}, DmaChange w e sig b k a m → DmaDevice w e a m

structure RingContract (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c : PlatformState) (i : Fin 16) (prof : InterruptProfile) : Prop where
  hidden : ∀ {m}, SameBacking m (raiseSignal (sig k) c).cpu.external →
    AgreeOutside (HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i) m (raiseSignal (sig k) c).cpu.external →
    HiddenTest e (raiseSignal (sig k) c) i m
  dma : ∀ {m}, DmaChange w e sig b k (raiseSignal (sig k) c) m →
    DmaTest e (raiseSignal (sig k) c) m
  writes : ∀ {t}, BusStep e (raiseSignal (sig k) c) t → Preserved w c t →
    Writes w prof sig k c i t
  device : RetiresAt e (raiseSignal (sig k) c) → DeviceRule w e sig b k (raiseSignal (sig k) c)

abbrev SlotFact := PlatformState → Fin 16 → Prop

def LiveSlot (I : Invariant) (L : SlotFact) : Prop :=
  ∀ {w e sig b k c}, At I w e sig b k c → c.cpu.CPL = 3 →
    ∃ i, c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some i ∧ L c i

def RingRule (I : Invariant) (L : SlotFact) (prof : InterruptProfile) : Prop :=
  ∀ {w e sig b k c i}, At I w e sig b k c → c.cpu.CPL = 3 →
    c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some i → L c i →
    RingContract w e sig b k c i prof

variable {I : Invariant} {L : SlotFact} {prof : InterruptProfile}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
variable {i : Fin 16} {k : Nat} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.raised (wr : Writes w prof sig k c i t) :
    Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (raiseSignal (sig k) c).cpu.external t.external.ram := by
  rw [(raised_fields (sig k) c).2.2.2.2.1]
  exact wr.nic

theorem atSlot (live : LiveSlot I L) (rule : RingRule I L prof)
    (h : At I w e sig b k c) (user : c.cpu.CPL = 3)
    (active : c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some i) :
    RingContract w e sig b k c i prof := by
  obtain ⟨j,active',fact⟩ := live h user
  have eq := Option.some.inj (active'.symm.trans active)
  exact rule h user active (eq ▸ fact)

theorem atRaisedSlot (live : LiveSlot I L) (rule : RingRule I L prof)
    (h : At I w e sig b k c) (user : (raiseSignal (sig k) c).cpu.CPL = 3)
    (active : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) c).cpu.CR3 = some i) :
    RingContract w e sig b k c i prof := by
  have fields := (raised_fields (sig k) c).2.2.2.2.2.2
  rw [fields.1] at user
  rw [fields.2.1] at active
  exact atSlot live rule h user active

theorem RingContract.retirement (r : RingContract w e sig b k c i prof)
    (run : InductiveRun I) (h : At I w e sig b k c) (cov : CoveredPrefix e sig b (k+1)) :
    ∃ t, BusStep e (raiseSignal (sig k) c) t ∧ Writes w prof sig k c i t ∧
      DeviceRule w e sig b k (raiseSignal (sig k) c) := by
  obtain ⟨t,ht,hp⟩ := h.retirement run cov
  exact ⟨t,ht,r.writes ht hp,r.device ⟨_,_,ht.retire⟩⟩

theorem At.afterService (h : At I w e sig b k c) (ht : BusStep e (raiseSignal (sig k) c) t) :
    Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) t.external.ram
      (complete e (raiseSignal (sig k) c) t).1.cpu.external := by
  have cfg : (raiseSignal (sig k) c).nic.cfg = b.nic.cfg :=
    (congrArg NicState.cfg (raised_fields (sig k) c).1).trans h.cfg
  have en := entry h.boot
  exact device_frame_on ht.retire ht.ram (cfg.symm ▸ en.dma) (cfg.symm ▸ en.bar)
    (fun _ hp => hp)

end Kernel.Proofs.Direct.RunSecurity
