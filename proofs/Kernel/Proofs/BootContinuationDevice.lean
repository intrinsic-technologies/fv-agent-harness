import Kernel.Proofs.BootContinuationMmio
import Kernel.Proofs.TableFrameSlots

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot (Suffix)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State}
  {x y : PlatformState} {q : BusCpu} {original m n : Ram} {sig : SignalSchedule} {k : Nat}

def regular (w : InitialWorld) (p : Addr) : Prop :=
  DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ MmioMemory w p

omit [Kernel.Proofs.NetworkConfig] in
theorem regularSupport (hw : valid w) {p : Addr} (hp : Support p) : regular w p :=
  ⟨support_declared hp,outside_mmio hw p hp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem regularDma (hw : valid w) {p : Addr} (hp : c6iMetalLayout.nicDma.contains p) : regular w p := by
  refine ⟨declared_nic (.inl hp),?_⟩
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at hp
  unfold MmioMemory
  rw [nic_addr hw]
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
    (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
  omega

structure DeviceInput [Bindings] (w : InitialWorld) (y : PlatformState) (q : BusCpu) : Prop where
  cpu : CpuInput q
  vmx : q.VMX_Operation_Mode = .Outside_VMX_Operation
  root : q.CR3 = y.cpu.CR3
  oracle : q.oracle = y.cpu.oracle
  viewEq : Matches (view y) (project q)
  stable : Frame (regular w) y.cpu.external q.external.ram
  backed : ∀ p, DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p → (peek y.cpu.external p).isSome →
    (peek q.external.ram p).isSome

namespace DeviceInput
variable [Bindings]

omit [Kernel.Proofs.NetworkConfig] in
theorem boot (h : DeviceInput w y q) (pre : BootPT.Ready y.cpu.external) :
    BootPT.Ready q.external.ram :=
  pre.frame (h.viewEq.mem.mono fun _ hp => Inputs.tables hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem slots (h : DeviceInput w y q) (pre : UcWalk.Slots y.cpu.external) :
    UcWalk.Slots q.external.ram :=
  BootPT.slots_keep pre (h.viewEq.mem.mono fun _ hp => Inputs.tables hp.area)

omit [Kernel.Proofs.NetworkConfig] in
theorem dma (h : DeviceInput w y q) (hw : valid w) :
    Frame c6iMetalLayout.nicDma.contains y.cpu.external q.external.ram :=
  h.stable.mono fun _ hp => regularDma hw hp

omit [Kernel.Proofs.NetworkConfig] in
theorem sample (h : DeviceInput w y q) (e : PlatformEnv) (len : Nat) (tick : Addr) :
    sampleAt q len tick = sampleAt (input e y) len tick := by
  change Sample.mk (oracleSkip q.oracle _) tick = Sample.mk (oracleSkip y.cpu.oracle _) tick
  rw [h.oracle]

end DeviceInput

def DeviceIssue (w : InitialWorld) (y : PlatformState) (book : X86.State Unit → X86.State Unit) : Prop :=
  ∀ status : UInt8, ∃ eff : Effect, DeclaredWrite w eff.write ∧
    ∀ [Bindings] (q : BusCpu), DeviceInput w y q → q.external.status = status →
      ∃ t : BusCpu, X86.Machine.step q = some (.next t) ∧
        residue t = book (eraseBus q) ∧ Realizes q t eff

private def replaceRam (x : PlatformState) (m : Ram) : PlatformState :=
  {x with cpu := {x.cpu with external := m}}

private def sampleStatus (e : PlatformEnv) (st : UInt8) : PlatformEnv :=
  {e with uartStatus := fun _ => st}

omit [Kernel.Proofs.NetworkConfig] in
private theorem variantsRel (rel : Rel w s original x y)
    (agree : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n) (outside : AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m original) :
    Rel w s original (replaceRam x m) (replaceRam y n) :=
  ⟨rel.index,rel.tsc,rel.cursor,rel.nic,rel.trace,
    congrArg (fun cpu : X86.State Ram => {cpu with external := m}) rel.cpu,agree,outside⟩

private theorem variantsInputs (rel : Rel w s original x y) (suffix : Suffix source tail s)
    (ready : CpuBoundary w tail y) (clear : ¬ Resume.Pending y)
    (status : UInt8) (backing : SameBacking n y.cpu.external)
    (outside : AgreeOutside (MmioMemory w) n y.cpu.external)
    (agree : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n) :
    @DeviceInput (bindAt source x) w y (input (sampleStatus source status) (replaceRam x m)) ∧
    @DeviceInput (bindAt tail y) w y (input (sampleStatus tail status) (replaceRam y n)) := by
  have f : Frame (regular w) y.cpu.external n := fun p hp => outside p hp.2
  have g : Frame (regular w) y.cpu.external m :=
    fun p hp => (agree p hp.1).trans (f p hp)
  have fy : Frame Support y.cpu.external n := f.mono fun _ hp => regularSupport ready.world hp
  have fx : Frame Support x.cpu.external m := fun p hp =>
    (g p (regularSupport ready.world hp)).trans (rel.support p hp).symm
  have h := rel.cpuBoundary suffix ready
  have mm : Frame Inputs y.cpu.external m :=
    g.mono fun _ hp => regularSupport ready.world (.inr (.inr hp))
  constructor
  · letI : Bindings := bindAt source x
    have mt := (h.cpuInput (rel.clear clear)).alternate ⟨m,status,[],[]⟩ fx
    refine ⟨mt,h.vmx,congrArg (·.CR3) rel.cpu,congrArg (·.oracle) rel.cpu,
      ⟨rel.matches.pc,rel.matches.regs,rel.matches.flags,mm⟩,g,?_⟩
    intro p hp hy
    change (peek m p).isSome
    rw [show peek m p = peek n p from agree p hp]
    exact (backing p).mpr hy
  · letI : Bindings := bindAt tail y
    have nt := (ready.cpuInput clear).alternate ⟨n,status,[],[]⟩ fy
    exact ⟨nt,ready.vmx,rfl,rfl,⟨rfl,rfl,rfl,fy.mono fun _ hp => .inr (.inr hp)⟩,f,
      fun p _ => (backing p).mpr⟩

theorem Rel.device {book : X86.State Unit → X86.State Unit}
    (rel : Rel w s original x y) (suffix : Suffix source tail s)
    (ready : CpuBoundary w tail y) (clear : ¬ Resume.Pending y)
    (stable : ∀ z older, book {z with traceEventsRev := z.traceEventsRev ++ older} =
      {book z with traceEventsRev := (book z).traceEventsRev ++ older})
    (issue : DeviceIssue w y book) : Attempt w s original source tail x y := by
  apply rel.attemptOfVariants suffix
  intro m n status backing outside agree orig
  obtain ⟨left,right⟩ := variantsInputs rel suffix ready clear status backing outside agree
  obtain ⟨eff,allowed,execute⟩ := issue status
  obtain ⟨u,lu,bu,ru⟩ := @execute (bindAt source x) _ left rfl
  obtain ⟨v,lv,bv,rv⟩ := @execute (bindAt tail y) _ right rfl
  have pair := variantsRel rel agree orig
  refine ⟨u,v,lu,lv,BusPair.ofDeclared pair ru rv allowed ?_⟩
  change residue u = {residue v with traceEventsRev := (residue v).traceEventsRev ++ s.cpu.traceEventsRev}
  rw [bu,bv,pair.erased (sampleStatus source status) (sampleStatus tail status),stable]

theorem ModelReplay.recorded {len : Nat} {use : Use} {taken : Addr → Bool}
    (ready : CpuBoundary w tail (raiseSignal (sig k) y))
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (issue : DeviceIssue w (raiseSignal (sig k) y) (record len use taken)) :
    ModelReplay w tail sig k y :=
  fun h => (h.rel.raise (sig k)).device h.suffix ready clear (record_trace len use taken) issue

end Kernel.Proofs.Direct.BootPair
