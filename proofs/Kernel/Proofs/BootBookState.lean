import Kernel.Proofs.BootPairState
import Kernel.Proofs.Replay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot (Suffix)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State} {original : Ram}
  {x y : PlatformState} {u v : BusCpu} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem support_declared {p : Addr} (hp : Support p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have bounds : (0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000) ∨
      (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000) ∨
      (0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000) := by
    unfold Support imm inText inRO Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at hp
    omega
  rcases bounds with code | stack | pages
  · exact .inl code
  · exact .inr (.inl stack)
  · exact .inr (.inr (.inl pages))

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.support (r : Rel w s original x y) :
    Frame Support y.cpu.external x.cpu.external :=
  fun p hp => r.mem p (support_declared hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.fixed (r : Rel w s original x y) : fixedPart x.cpu = fixedPart y.cpu := by
  rw [r.cpu]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.matches (r : Rel w s original x y) : Matches (view y) (view x) := by
  have pc := congrArg (fun z : X86.State Ram => z.RIP) r.cpu
  have regs := congrArg (fun z : X86.State Ram => z.GPR) r.cpu
  have flags := congrArg (fun z : X86.State Ram => z.RFLAGS) r.cpu
  exact ⟨pc,regs,flags,r.support.mono (fun _ hp => .inr (.inr hp))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.sample (r : Rel w s original x y) (source tail : PlatformEnv) (len : Nat) :
    sampleAt (input source x) len x.tsc = sampleAt (input tail y) len y.tsc := by
  have oracle : x.cpu.oracle = y.cpu.oracle := by rw [r.cpu]
  change Sample.mk (oracleSkip x.cpu.oracle _) x.tsc = Sample.mk (oracleSkip y.cpu.oracle _) y.tsc
  rw [oracle,r.tsc]

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.clear (r : Rel w s original x y) (clear : ¬ Resume.Pending y) :
    ¬ Resume.Pending x := by
  unfold Resume.Pending
  rw [r.cpu]
  exact clear

theorem Rel.cpuBoundary (r : Rel w s original x y) (suffix : Suffix source tail s)
    (ready : CpuBoundary w tail y) : CpuBoundary w source x := by
  have static := ((GrubBoot.suffix_iff_pointwise source tail s).mp suffix).1
  have f := r.fixed
  have ev : x.cpu.Current_Event = y.cpu.Current_Event := congrArg (·.Current_Event) f
  refine ⟨ready.world,ready.code.frame (r.support.mono (fun _ hp => .inl hp)),?_,?_,?_,
    Eq.trans (congrArg (fun z => z.AET_EVENT_CTRL.ENABLE) f) ready.aet,?_,
    Eq.trans (congrArg (fun z => z.Event_Blocked.NMI_BLOCKED) f) ready.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) f) ready.vmx,?_⟩
  · intro p hp
    change (peek x.cpu.external p).isSome
    rw [r.support p (.inr (.inr hp))]
    exact ready.present p hp
  · intro tick
    rw [← static]
    exact EntryCore.transfer (inst := mkStepBindings tail.staticBindings tick)
      (s := input tail y) (t := input source x) (ready.atTime tick) f
      (r.support.mono (fun _ hp => .inr (.inl hp)))
  · exact executionReady_of_fixedPart ready.run
      (congrArg (fun z => {z with Current_Event := Asynchronous_Event_Type.No_Event}) f)
  · exact (extractLsb'_rflags_of_fixedPart f 9 (by decide) (by decide) (by decide)).trans ready.masked
  · rw [ev]
    exact ready.event

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.erased (r : Rel w s original x y) (source tail : PlatformEnv) :
    eraseBus (input source x) = {eraseBus (input tail y) with
      traceEventsRev := (eraseBus (input tail y)).traceEventsRev ++ s.cpu.traceEventsRev} := by
  change ({x.cpu with external := ()} : X86.State Unit) =
    {y.cpu with traceEventsRev := y.cpu.traceEventsRev ++ s.cpu.traceEventsRev, external := ()}
  rw [← r.trace]
  exact congrArg (fun z : X86.State Ram => {z with external := ()}) r.cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.book (r : Rel w s original x y) (stable : TraceStable op)
    (left : residue u = op.book (eraseBus (input source x)))
    (right : residue v = op.book (eraseBus (input tail y))) :
    residue u = {residue v with traceEventsRev := v.traceEventsRev ++ s.cpu.traceEventsRev} := by
  change residue u =
    {residue v with traceEventsRev := (residue v).traceEventsRev ++ s.cpu.traceEventsRev}
  rw [left,right,r.erased source tail]
  exact stable _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem BusPair.ofEffects {eff : Effect} (r : Rel w s original x y)
    (left : Realizes (input source x) u eff) (right : Realizes (input tail y) v eff)
    (allowed : eff.write.allowed)
    (book : residue u = {residue v with traceEventsRev := v.traceEventsRev ++ s.cpu.traceEventsRev}) :
    BusPair w s original u v := by
  have trace : u.traceEventsRev = v.traceEventsRev ++ s.cpu.traceEventsRev := by
    have eq := congrArg (fun z : X86.State Unit => z.traceEventsRev) book
    exact eq
  have l := Write.log allowed (input source x).external
  have g := Write.log allowed (input tail y).external
  refine ⟨trace,?_,?_,?_,?_,?_⟩
  · let fill := fun (z : X86.State Unit) (ip : Addr) (regs : Runtime.Array 32 Addr) (fl : Addr) =>
      ({z with external := u.external, RIP := ip, GPR := regs, RFLAGS := fl} : BusCpu)
    change fill (residue u) u.RIP u.GPR u.RFLAGS =
      fill {residue v with traceEventsRev := u.traceEventsRev} v.RIP v.GPR v.RFLAGS
    rw [book,trace,left.pc,left.regs,left.flags,right.pc,right.regs,right.flags]
  · rw [left.bus,right.bus,l.2,g.2]
    rfl
  · rw [left.bus,right.bus,l.1,g.1]
    rfl
  · rw [left.bus,right.bus,Write.projection,Write.projection]
    exact Write.pair (z := eff.write) (P := DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w)
      (m := y.cpu.external) (n := x.cpu.external) r.mem
  · rw [left.bus,Write.projection]
    intro p hp
    exact (Write.keep allowed x.cpu.external p
      (fun work => hp (support_declared (.workspace work)))).trans (r.outside p hp)

end Kernel.Proofs.Direct.BootPair
