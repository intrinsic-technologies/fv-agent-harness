import Kernel.Proofs.SlotModelTrapCert
import Kernel.Proofs.MacLogJournal

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {p : Addr}
variable {t : BusCpu} {eff : Effect}

theorem Workspace.device (hw : valid w) (h : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) : ¬ Workspace p :=
  fun hit => hit.elim (SlotModel.Workspace.device hw h)
    fun ist => UserRun.trap_off_nic hw ist.trap h

theorem Workspace.code (h : imm p) : ¬ Workspace p := by
  rintro (reg | ist)
  · exact SlotModel.Workspace.code h reg
  unfold Ist at ist
  unfold imm inText inRO at h
  omega

theorem Workspace.scratch (h : NmiFrameBytes awsInterruptProfile p) : ¬ Workspace p := by
  rintro (reg | ist)
  · exact SlotModel.Workspace.scratch h reg
  unfold Ist at ist
  rw [InterruptFrame.inside] at h
  omega

theorem Workspace.descriptors (h : Descriptors.Area p) : ¬ Workspace p := by
  rintro (reg | ist)
  · exact SlotModel.Workspace.descriptors h reg
  unfold Descriptors.Area at h
  unfold Ist at ist
  omega

theorem Workspace.fixed (hw : valid w) (h : Fixed w p) : ¬ Workspace p := by
  rintro (reg | ist)
  · exact SlotModel.Workspace.fixed hw h reg
  rcases h with code | key | outside
  · exact Workspace.code code (.inr ist)
  · have := (payload_iff hw _ _).mp key
    unfold Ist at ist
    omega
  · apply outside
    right; left
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    unfold Ist at ist
    omega

theorem Inputs.stable (hw : valid w) (h : Inputs p) : Resume.StableByte w p := by
  rcases h with reg | ist
  · exact Direct.Inputs.stable hw reg
  exact ⟨fun nm => Workspace.scratch nm (.inr ist),
    fun dma => UserRun.trap_off_nic hw ist.trap
      (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid dma)⟩

theorem Support.low (h : Support p) : p.toNat < 2^30 := by
  rcases h with code | tables | reg | ist
  · exact Direct.Support.low (.inl code)
  · exact Direct.Support.low (.inr (.inl tables))
  · exact Direct.Support.low (.inr (.inr reg))
  · exact Nat.lt_trans ist.2 (by decide)

namespace Allowed

variable {d : Write}

theorem keep (h : Allowed d) (m : Ram) :
    Frame (fun p => ¬ Workspace p) m (d.ram m) := by
  cases d with
  | none => exact .refl _
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact fun p hp => memStore_getElem?_of_ne m a v p (fun i hi he => hp (he ▸ h.byte i hi))

theorem log (h : Allowed d) (m : Uart.Bus) :
    (d.bus m).storesRev = d.journal.reverse ++ m.storesRev ∧
    (d.bus m).writesRev = m.writesRev := by
  cases d with
  | none => exact ⟨rfl,rfl⟩
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact BusMemory.exact_log _ _ _ h.1

theorem dest (h : Allowed d) {p : Addr} {b : UInt8} (hx : (p,b) ∈ d.journal) :
    Workspace p := by
  cases d with
  | none => cases hx
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp hx
    exact h.byte i hi

end Allowed

trap_rule outside_mmio
trap_rule outside_payload
trap_rule CpuInput.alternate
trap_rule Realizes.replay
trap_rule Site.replay

namespace InterruptReplay
abbrev Region := Support

theorem Region.off_mmio (hw : valid w) (p : Addr) (h : Region p) :
    ¬ MmioMemory w p := outside_mmio hw p h

theorem Region.off_payload (hw : valid w) (id : InodeId) (p : Addr) (h : Region p) :
    ¬ w.inPayload id p := outside_payload hw id p h

def Uniform (e : PlatformEnv) (a : PlatformState) (t : BusCpu) : Prop :=
  BusStep e a t ∧ ∀ {m : Ram} (status : UInt8) {P : Addr → Prop},
    (∀ p, Region p → ¬ P p) → AgreeOutside P m a.cpu.external →
    letI : Bindings := bindAt e a
    ∃ u, Uart.instruction {a.cpu with external := m} status = some (.next u) ∧
      Replay P t u ⟨m,status,[],[]⟩

end InterruptReplay

trap_rule InterruptReplay.Uniform.noMmio
trap_rule InterruptReplay.Uniform.replay
trap_rule InterruptReplay.Uniform.privateOfConfig

structure Issued (e : PlatformEnv) (b : PlatformState) (t : BusCpu) (eff : Effect) : Prop where
  uniform : InterruptReplay.Uniform e b t
  allowed : Allowed eff.write
  raw : Realizes (input e b) t eff

theorem Issued.replays (h : Issued e b t eff) : MacLog.Replays e b :=
  MacLog.Replays.realizes h.uniform.1 h.raw

theorem issue [Kernel.Proofs.NetworkConfig] {op : Form} (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (clear : ¬ Resume.Pending b) (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ t, Issued e b t (op.eval (view b) (sampleAt (input e b) op.bytes.length b.tsc)) := by
  letI : Bindings := bindAt e b
  have cpu : CpuInput (input e b) :=
    ⟨(h.cpuInput clear).armed,h.code.codeImage,.ofTrap h.present back⟩
  obtain ⟨allowed,t,step,_,raw⟩ :=
    site.checked b.tsc rfl (input e b) cpu h.vmx site.bytes guard
  refine ⟨t,⟨step,?_⟩,allowed,raw⟩
  intro m status P sep same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  obtain ⟨v,u,hv,hu,replay⟩ :=
    Site.replay (s := input e b) site b.tsc rfl h.vmx cpu guard other sep same rfl rfl
  have eq : v = t := StepResult.next.inj (Option.some.inj (hv.symm.trans step))
  subst v
  exact ⟨u,hu,replay⟩

end Kernel.Proofs.Direct.SlotModel.Trap
