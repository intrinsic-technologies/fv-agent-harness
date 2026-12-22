import Kernel.Proofs.LiveSample
import Kernel.Proofs.MoveRules
import Kernel.Proofs.Loop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def scrubPc (j : Nat) : Addr := bump (0x208c49 + 12*j)
def scrubAddr (j : Nat) : Addr := bump (0x1208fd8 + 8*j)
def scrubMode (j : Nat) : AddrMode := .abs none 0 (BitVec.ofNat 32 (0x1208fd8 + 8*j))
def scrubBytes (j : Nat) := (Form.storeImm 0x48 (scrubMode j) 0).bytes

def scrubEffect (j : Nat) (s : BusCpu) : Effect :=
  ⟨scrubPc (j+1),s.GPR,s.RFLAGS,.store (scrubAddr j) 0#64⟩

variable {j : Nat} {s t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubEncoded (hj : j < 5) : Encoded (scrubPc j) (scrubBytes j) := by
  have all : ∀ i : Fin 5, Encoded (scrubPc i.val) (scrubBytes i.val) := by decide +kernel
  exact all ⟨j,hj⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubSite (hj : j < 5) : KernelLinkMap.pinned.isPrivateIst2ScrubPc (scrubPc j) := by
  have all : ∀ i : Fin 5, KernelLinkMap.pinned.isPrivateIst2ScrubPc (scrubPc i.val) := by
    unfold KernelLinkMap.isPrivateIst2ScrubPc
    decide +kernel
  exact all ⟨j,hj⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubBounds (hj : j < 5) :
    0x1208fd8 ≤ (scrubAddr j).toNat ∧ (scrubAddr j).toNat + 8 ≤ 0x1209000 := by
  unfold scrubAddr bump
  rw [addr_nat (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubInside (hj : j < 5) : Inside (NmiFrameBytes awsInterruptProfile) (scrubAddr j) 8 := by
  have := scrubBounds hj
  exact ⟨by omega,by omega,fun p lo hi => (InterruptFrame.inside p).mpr (by omega)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubAddress (hj : j < 5) (s : BusCpu) : (scrubMode j).addrAt s 12 = scrubAddr j := by
  rw [effective]
  have all : ∀ i : Fin 5,
      (BitVec.ofNat 32 (0x1208fd8 + 8*i.val)).signExtend 64 = scrubAddr i.val := by decide
  exact all ⟨j,hj⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubAdvance (j : Nat) : scrubPc j + 12#64 = scrubPc (j+1) := by
  have eq : 0x208c49 + 12*j + 12 = 0x208c49 + 12*(j+1) := by omega
  exact (bump_add _ 12).trans (congrArg bump eq)

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubWritable [Bindings] (hj : j < 5) (h : InterruptFrame.Backed s.external.ram) :
    DataWritable s (scrubAddr j) 8 :=
  h.writable _ (scrubBounds hj)

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubCpu [Bindings] (hj : j < 5) (h : CpuInput s)
    (back : InterruptFrame.Backed s.external.ram) (pc : s.RIP = scrubPc j) :
    ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = record 12 .store (fun _ => false) (eraseBus s) ∧
      Realizes s t (scrubEffect j s) := by
  have hc : Encoded s.RIP (scrubBytes j) := pc.symm ▸ scrubEncoded hj
  have hw : DataWritable s ((scrubMode j).addrAt s 12) 8 := by
    rw [scrubAddress hj]
    exact scrubWritable hj back
  have step := IRQ.Library.X86Proofs.mov_m64_imm32_step s h.armed 0x48
    (by unfold RexWPrefix; decide) (scrubMode j) (by intro eq; cases eq)
    rfl rfl 0 (encodedAt h hc) hc.low hw
  refine ⟨_,step,rfl,rfl,?_,rfl,rfl,?_,.memory "store"⟩
  · exact (advancePC h.armed.ready (BitVec.add s.RIP 12#64)).trans (by rw [pc]; exact scrubAdvance j)
  · rw [afterStep_store_external]
    change memStore s.external ((scrubMode j).addrAt s 12) 0#64 =
      memStore s.external (scrubAddr j) 0#64
    rw [scrubAddress hj]

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubFrame (hj : j < 5) (m : Uart.Bus) :
    Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p) m.ram
      (memStore m (scrubAddr j) 0#64).ram := by
  rw [bus_store_ram]
  intro p hp
  exact memStore_getElem?_of_ne _ _ _ p fun i hi eq => hp (eq ▸ (scrubInside hj).byte i hi)

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubReplay {other : Uart.Bus} {u : BusCpu} {P : Addr → Prop}
    (hj : j < 5) (h : Realizes s t (scrubEffect j s))
    (alt : Realizes {s with external := other} u (scrubEffect j s))
    (book : residue t = residue u)
    (sep : ∀ p, InterruptReplay.Region p → ¬ P p) (same : AgreeOutside P other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev) (out : s.external.writesRev = other.writesRev) :
    Replay P t u other := by
  have ht : t.external = memStore s.external (scrubAddr j) 0#64 := h.bus
  have hu : u.external = memStore other (scrubAddr j) 0#64 := alt.bus
  have low := (scrubInside hj).1
  have wr := BusMemory.exact_log s.external (scrubAddr j) 0#64 low
  have wr' := BusMemory.exact_log other (scrubAddr j) 0#64 low
  have mem : Frame (fun p => ¬ P p) s.external.ram other.ram := same
  refine ⟨⟨h.full alt book,?_,?_⟩,?_,?_⟩
  · rw [ht,hu,wr.2,wr'.2,out]
  · rw [ht,hu,bus_store_ram,bus_store_ram]
    exact fun p hp => (mem.storeBoth (scrubAddr j) 0#64 p hp).symm
  · rw [hu]
    exact fun p hp => scrubFrame hj other p fun hit => sep p (.inr (.inr hit)) hp
  · rw [ht,hu,wr.1,wr'.1,log]

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

structure ScrubIssue (e : PlatformEnv) (b : PlatformState) (j : Nat) (t : BusCpu) : Prop where
  slot : j < 5
  pc : b.cpu.RIP = scrubPc j
  writable : letI : Bindings := bindAt e b
             DataWritable (input e b) (scrubAddr j) 8
  uniform : InterruptReplay.Uniform e b t
  book : residue t = record 12 .store (fun _ => false) (eraseBus (input e b))
  raw : Realizes (input e b) t (scrubEffect j (input e b))

theorem scrubIssue (h : Live.Ready w e b) (clear : ¬ Resume.Pending b)
    (hj : j < 5) (pc : b.cpu.RIP = scrubPc j) : ∃ t, ScrubIssue e b j t := by
  letI : Bindings := bindAt e b
  have cpu := h.cpu.cpuInput clear
  have back := Nmi.Context.backed h.context
  obtain ⟨t,step,book,raw⟩ := scrubCpu hj cpu back pc
  refine ⟨t,hj,pc,scrubWritable hj back,⟨step,?_⟩,book,raw⟩
  intro m status P sep same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  have fr : Frame InterruptReplay.Region (input e b).external.ram other.ram :=
    InterruptReplay.region_frame sep same
  obtain ⟨u,step',book',raw'⟩ := scrubCpu hj
    (cpu.alternate other (fr.mono fun _ hp => .inl hp)) (InterruptReplay.backed back fr) pc
  exact ⟨u,step',scrubReplay (other := other) hj raw raw' (book.trans book'.symm) sep same rfl rfl⟩

namespace ScrubIssue

variable (issue : ScrubIssue e b j t)
include issue

omit [Kernel.Proofs.NetworkConfig] in
theorem bus : t.external = memStore (input e b).external (scrubAddr j) 0#64 :=
  issue.raw.bus

omit [Kernel.Proofs.NetworkConfig] in
theorem ram : t.external.ram = memStore b.cpu.external (scrubAddr j) 0#64 := by
  rw [issue.bus,bus_store_ram]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem frame : Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p)
    b.cpu.external t.external.ram := by
  rw [issue.bus]
  exact scrubFrame issue.slot _

omit [Kernel.Proofs.NetworkConfig] in
theorem journal : storesAt e b = BusMemory.entries (scrubAddr j) 0#64 := by
  rw [issue.uniform.1.stores,issue.bus,BusMemory.chronological]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem stored {p : Addr} {v : UInt8} (hit : (p,v) ∈ storesAt e b) :
    KernelLinkMap.pinned.isPrivateIst2ScrubPc b.cpu.RIP ∧
    NmiFrameBytes awsInterruptProfile p ∧ v = 0 := by
  rw [issue.journal] at hit
  obtain ⟨i,hi,rfl,rfl⟩ := (BusMemory.entry_iff _ _ _ _).mp hit
  exact ⟨issue.pc.symm ▸ scrubSite issue.slot,(scrubInside issue.slot).byte i hi,
    by simp [storedByte]⟩

end ScrubIssue

end Kernel.Proofs.Direct.KeyHandoff
