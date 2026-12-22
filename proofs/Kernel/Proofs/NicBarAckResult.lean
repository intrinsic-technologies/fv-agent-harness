import Kernel.Proofs.NicBarAckPlan
import Kernel.Proofs.NicBarDrainPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Ack
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions
open EntryRestore.Handoff (StringStep)
open Drain (Saved word)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def outside (w : InitialWorld) (p : Addr) := Resume.StableByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p

structure Complete (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start : Nat) (exit : Addr) (head : Fin 32)
    (dst : BitVec 3) (h q : Nat) (up : Bool) (i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  pc : y.cpu.RIP = exit
  keep : KeepsRegs [(srcReg dst).val] x.cpu.GPR y.cpu.GPR
  count : y.cpu.GPR[head] = x.cpu.GPR[head]
  status : y.cpu.GPR[2] = x.cpu.GPR[2]
  string : StringStep x y
  frame : Frame (outside w) x.cpu.external y.cpu.external
  control : ControlRun q up e sig i x j y
  writes : Span e sig (fun _ _ _ r => DrainWrites r) i x j y
  rx : RunService.BootRx e sig b i x → RunService.BootRx e sig b j y
  saved : Saved e sig b start q up j y
  credits : x.cpu.GPR[2] = 2 → y.nic.dev.ctrl.credits = q+16
  ack : x.cpu.GPR[2] = 2 → h ≠ q →
    ∃ k, i ≤ k ∧ j = k+1 ∧ Acknowledged (traceWith e sig b) (obsWith e sig b) k q

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p exit : Addr} {old head : Fin 32} {dst : BitVec 3} {start h q i j : Nat}
  {up : Bool} {b x y : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem outside_word (hw : valid w) (fr : Frame (outside w) x.cpu.external y.cpu.external) :
    word y = word x := by
  have hit : Inside Inputs 0x123ffa4 4 := by direct_guard []
  exact fr.load (n := 32) (hit.mono fun a hp =>
    ⟨Inputs.stable hw hp,regionOutside hw a (.inl (.inr (.inr hp)))⟩)

theorem Route.keep (route : Route w e sig p exit dst h q i x j y) :
    KeepsRegs [(srcReg dst).val] x.cpu.GPR y.cpu.GPR := by
  intro t ht ne
  rcases route.path with ⟨_,regs,_⟩|⟨_,_,regs,_⟩
  · rw [regs]
  · simp at ne
    rw [regs,updated,Vector.getElem_set_ne _ _ (Ne.symm ne)]

theorem Route.frame (route : Route w e sig p exit dst h q i x j y) :
    Frame (outside w) x.cpu.external y.cpu.external := by
  rcases route.path with ⟨_,_,run⟩|⟨_,_,_,k,a,run,_,credit⟩
  · exact run.frame.mono fun _ hp => hp.1
  obtain ⟨_,_,_,_,_,_,stable,_,ret⟩ := credit.result.last
  exact ((run.frame.trans stable).mono (Q := outside w) fun _ hp => hp.1).trans (ret.frame.mono fun _ hp => hp.2)

theorem Route.rx (route : Route w e sig p exit dst h q i x j y)
    (rx : RunService.BootRx e sig b i x) : RunService.BootRx e sig b j y := by
  rcases route.path with ⟨_,_,run⟩|⟨_,_,_,_,_,run,_,credit⟩
  · exact run.rx rx
  · exact (run.rx rx).aenq credit.result

theorem Route.writes (route : Route w e sig p exit dst h q i x j y) :
    Span e sig (fun _ _ _ r => DrainWrites r) i x j y := by
  rcases route.path with ⟨_,_,run⟩|⟨_,_,_,_,_,run,_,credit⟩
  · exact run.path.map fun _ _ _ _ _ st => .inl st.tracked.quiet.2.2
  · exact Span.trans (run.path.map fun _ _ _ _ _ st => .inl st.tracked.quiet.2.2)
      credit.drainWrites

theorem Route.complete (route : Route w e sig p exit dst h q i x j y)
    (code : Code p exit old head dst) (saved : Saved e sig b start q up i x)
    (active : x.nic.dev.resetting = false)
    (groups : x.nic.dev.ctrl.groups ≠ 0 ∨ x.nic.dev.ctrl.disabled = true)
    (paid : x.nic.dev.ctrl.credits = h+16) (bound : q+16 < 0xffffffff) :
    Complete w e sig b start exit head dst h q up i x j y := by
  have same := outside_word route.ready.cpu.world route.frame
  have kept : y.cpu.GPR[head] = x.cpu.GPR[head] := by
    apply route.keep _ head.isLt
    simp only [List.mem_singleton]
    exact fun eq => code.distinct (Fin.ext eq.symm)
  have dstReg := code.dstReg
  have status := route.keep 2 (by decide) (by simp; omega)
  have tail := route.writes
  have rx := route.rx (b := b)
  rcases route.path with ⟨skip,_,run⟩|⟨_,_,_,k,a,run,ip,credit⟩
  · obtain ⟨path,credits⟩ := saved.state.throughQuiet run.path
    have eq : x.cpu.GPR[2] = 2 → h = q := fun ok => Or.resolve_right skip (fun bad => bad ok)
    exact ⟨route.ready,route.pc,route.keep,kept,status,route.string,route.frame,path,tail,rx,
      saved.keep path same,fun ok => by rw [credits,paid,eq ok],
      fun ok ne => (ne (eq ok)).elim⟩
  have path := (saved.state.throughQuiet run.path).1
  have live : a.nic.dev.resetting = false := (congrArg Ena.Device.resetting path.same).trans active
  have group : a.nic.dev.ctrl.groups = x.nic.dev.ctrl.groups :=
    congrArg (fun dev => dev.ctrl.groups) path.same
  have off : a.nic.dev.ctrl.disabled = x.nic.dev.ctrl.disabled :=
    congrArg (fun dev => dev.ctrl.disabled) path.same
  obtain ⟨last,credits⟩ := credit.control path.state live (by rw [group,off]; exact groups) bound
  have mid := saved.quiet run
  obtain ⟨t,lo,fin,ack⟩ := credit.ack mid.actual mid.covered (by rw [ip]; exact code.ack)
  have early := run.path.fold (fun n _ => i ≤ n) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  exact ⟨route.ready,route.pc,route.keep,kept,status,route.string,route.frame,path.trans last,
    tail,rx,saved.keep (path.trans last) same,fun _ => credits,
    fun _ _ => ⟨t,Nat.le_trans early lo,fin,ack⟩⟩

end Kernel.Proofs.Direct.NicBar.Ack
