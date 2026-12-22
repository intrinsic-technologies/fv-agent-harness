import Kernel.Proofs.NicBarHeaderOwner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Header
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (counter)
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def destination (p : Addr) (op : UInt8) (r : Regs) := if busy op r then busyPc p else markPc p

structure Decision (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Addr) (op : UInt8) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState)
    : Prop extends GroupSpan w e sig i x j y where
  pc : y.cpu.RIP = destination p op x.cpu.GPR
  regs : y.cpu.GPR = compared op x.cpu.GPR
  branch : ∃ t s o, i+6 ≤ t ∧ j = t+1 ∧ Span e sig (NicExec.Quiet w e sig) i x t s ∧
    s.cpu.CPL = 0 ∧ s.cpu.RIP = jumpPc p ∧ s.cpu.GPR = compared op x.cpu.GPR ∧
    (condHolds 5 (StatusFlags.ofRFLAGS s.cpu.RFLAGS) = true ↔ busy op x.cpu.GPR) ∧
    Edge e sig t s y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p : Addr} {op : UInt8} {h i j k : Nat} {up : Bool} {b x y a : PlatformState}

theorem Sites.decideOwner (code : Sites p op) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (ip : x.cpu.RIP = checkPc p) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 7 i x
      (Decision w e sig p op i x) := by
  have cert := code.compareGuard (x := view x) ip
  apply (groupRegisters (sig := sig) (i := i) he ready cert.direction
    (fun _ out => out.1.2.2)).history.bind (m := 1)
  rintro k a ⟨_,lo,part,v,⟨⟨atJump,regs,_⟩,cond⟩,mt⟩
  have addr := mt.pc.trans atJump
  have values : a.cpu.GPR = compared op x.cpu.GPR := mt.regs.trans regs
  have taken : condHolds 5 (StatusFlags.ofRFLAGS (view a).flags) = true ↔ busy op x.cpu.GPR := by
    rw [mt.flags]
    exact cond
  have branch := code.branchGuard (v := view a) addr
  have dest : (if condHolds 5 (StatusFlags.ofRFLAGS (view a).flags) then busyPc p else markPc p) =
      destination p op x.cpu.GPR := by
    unfold destination
    by_cases yes : busy op x.cpu.GPR
    · rw [ite_eq_left (taken.mpr yes),ite_eq_left yes]
    · rw [ite_eq_right (fun p => yes (taken.mp p)),ite_eq_right yes]
  rw [dest] at branch
  apply (captureBranch (sig := sig) (i := k) he part.ready branch).weaken
  intro j y out
  obtain ⟨t,s,o,le,rfl,path,same,priv,edge⟩ := out.last
  refine ⟨part.trans out.toGroupSpan,out.next,out.regs.trans values,
    t,s,o,Nat.le_trans lo le,rfl,part.path.trans path,priv,same.pc.trans addr,
    same.regs.trans values,?_,edge⟩
  change condHolds 5 (StatusFlags.ofRFLAGS (view s).flags) = true ↔ _
  rw [same.flags]
  exact taken

structure Probe (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Addr) (op : UInt8) (h : Nat) (up : Bool)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  keep : KeepsRegs [2,6,7,8] x.cpu.GPR y.cpu.GPR
  count : y.cpu.GPR[counter op].toNat = h
  index : y.cpu.GPR[7].toNat = h%16
  control : ControlRun h up e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  string : StringStep x y
  frame : Frame (Resume.StableByte w) x.cpu.external y.cpu.external
  history : ∃ k a, Owner w e sig p op h up i x k a ∧ Decision w e sig p op k a j y
  route : (y.cpu.RIP = markPc p ∧ ∃ t s, i ≤ t ∧ t < j ∧
      ControlRun h up e sig i x t s ∧ s.nic.dev.ctrl.produced = h) ∨
    (y.cpu.RIP = busyPc p ∧ h < y.nic.dev.ctrl.produced ∧
      (y.cpu.GPR[8].setWidth 8).toNat = (ramReadByte y.cpu.external (eventDst h + 4)).toNat)

theorem Probe.rx (out : Probe w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : RunService.BootRx e sig b j y := by
  obtain ⟨_,_,before,last⟩ := out.history
  exact last.toGroupSpan.rx (before.rx rx)

theorem Sites.probeResult (code : Sites p op) (pre : Start p op h up x)
    (read : Owner w e sig p op h up i x k a) (out : Decision w e sig p op k a j y) :
    Probe w e sig p op h up i x j y := by
  have keep : KeepsRegs [2,6] a.cpu.GPR y.cpu.GPR := by rw [out.regs]; exact compared_keep _ _
  have full : KeepsRegs [2,6,7,8] x.cpu.GPR y.cpu.GPR :=
    (read.keep.mono (by intro n hn; simp at hn ⊢; grind)).trans
      (keep.mono (by intro n hn; simp at hn ⊢; grind))
  have off : (counter op).val ∉ [2,6,7,8] := by rcases code.which with rfl|rfl <;> decide
  obtain ⟨run,credit⟩ := read.control.state.throughQuiet out.path
  refine ⟨out.ready,full,(congrArg BitVec.toNat (full _ (counter op).isLt off)).trans pre.count,
    (congrArg BitVec.toNat (keep 7 (by decide) (by decide))).trans read.index,
    read.control.trans run,credit.trans read.credits,read.string.trans out.string,
    read.frame.trans out.frame,⟨k,a,read,out⟩,?_⟩
  by_cases hit : busy op a.cpu.GPR
  · obtain ⟨used,flags⟩ := read.published hit
    refine .inr ⟨out.pc.trans (ite_eq_left hit),(run.slot used).1,?_⟩
    rw [keep 8 (by decide) (by decide),(run.header read.control.state used).1]
    exact flags
  obtain ⟨t,s,_,lo,eq,early,_,_,_,_,empty⟩ := read.sample
  obtain ⟨l,_,_,start,last,_⟩ := out.branch
  exact .inl ⟨out.pc.trans (ite_eq_right hit),t,s,lo,by omega,early,empty hit⟩

theorem Sites.probe (code : Sites p op) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (pre : Start p op h up x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 12 i x
      (Probe w e sig p op h up i x) := by
  apply (code.readOwner (i := i) (sig := sig) he ready pre).bind (m := 7)
  intro k a read
  exact (code.decideOwner (i := k) (sig := sig) he read.ready read.pc).weaken
    (fun out => code.probeResult pre read out)

end Kernel.Proofs.Direct.NicBar.Header
