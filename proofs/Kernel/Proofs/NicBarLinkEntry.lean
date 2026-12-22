import Kernel.Proofs.NicBarLinkMemory
import Kernel.Proofs.NicBarLinkRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Initial (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start i : Nat) (x : PlatformState) : Prop where
  ready : Ready w e x
  pc : x.cpu.RIP = 0x2091bc
  sp : x.cpu.GPR[4] = 0x123fe90
  bp : x.cpu.GPR[5] = 0x123ffd0
  base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase
  bar : x.cpu.GPR[14] = 0xa8000040
  nz : NanoTime.mhz x.cpu.external ≠ 0
  active : x.nic.dev.resetting = false
  groups : x.nic.dev.ctrl.groups ≠ 0 ∨ x.nic.dev.ctrl.disabled = true
  state : EventState 0 false x
  paid : x.nic.dev.ctrl.credits = 16
  actual : traceWith e sig b i = x
  covered : CoveredPrefix e sig b i
  history : EventHistory (traceWith e sig b) (obsWith e sig b) start i

structure Top (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start n h : Nat) (up : Bool) (i : Nat) (x : PlatformState) : Prop
    extends Drain.Start w e sig b start 0x2091e9 0xc3 0 h up i x where
  sp : x.cpu.GPR[4] = 0x123fe90
  nz : NanoTime.mhz x.cpu.external ≠ 0
  rounds : x.cpu.GPR[12] = bump n
  before : n < limit
  room : h ≤ 16*n

structure Entered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  part : Part w e sig i x j y
  keep : KeepsRegs [0,1,2,3,6,12,13] x.cpu.GPR y.cpu.GPR
  mask : y.cpu.GPR[13] = (memLoad x.cpu.external 0x62a9ec 32).setWidth 64
  top : Top w e sig b start 0 0 false j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a z y : PlatformState} {start i j k l : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem groupsAfter (same : persistent y.nic.dev = persistent x.nic.dev)
    (groups : x.nic.dev.ctrl.groups ≠ 0 ∨ x.nic.dev.ctrl.disabled = true) :
    y.nic.dev.ctrl.groups ≠ 0 ∨ y.nic.dev.ctrl.disabled = true := by
  have g : y.nic.dev.ctrl.groups = x.nic.dev.ctrl.groups := congrArg (fun d => d.ctrl.groups) same
  have d : y.nic.dev.ctrl.disabled = x.nic.dev.ctrl.disabled :=
    congrArg (fun d => d.ctrl.disabled) same
  rw [g,d]
  exact groups

omit [Kernel.Proofs.NetworkConfig] in
theorem setupZero (v : View) (hw : valid w)
    (fr : Frame (Resume.StableByte w) (setupRam v) y.cpu.external) : Drain.word y = 0 := by
  have hit : Inside Inputs 0x123ffa4 4 := by direct_guard []
  exact (fr.load (n := 32) (hit.mono fun _ => Inputs.stable hw)).trans
    (read_back _ 0x123ffa4 0#32 (by decide) (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem firstKeep (regs : a.cpu.GPR = firstRegs (view x)) :
    KeepsRegs [12,13] x.cpu.GPR a.cpu.GPR := by
  intro t ht ne
  simp at ne
  simp (disch := omega) only [regs,firstRegs,readGroups,Vector.getElem_set_ne] <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem scanKeep (regs : y.cpu.GPR = scanRegs z.cpu.GPR) :
    KeepsRegs [0,1,3] z.cpu.GPR y.cpu.GPR := by
  intro t ht ne
  simp at ne
  simp (disch := omega) only [regs,scanRegs,clearRegs,Vector.getElem_set_ne]

omit [Kernel.Proofs.NetworkConfig] in
private theorem maskValue (regs : a.cpu.GPR = firstRegs (view x)) :
    a.cpu.GPR[13] = (memLoad x.cpu.external 0x62a9ec 32).setWidth 64 := by
  rw [regs,firstRegs,Vector.getElem_set_ne _ _ (by decide),readGroups,Vector.getElem_set_self,
    resultRam,read_past _ _ _ _ _ (by decide)] <;> rfl

private theorem enter (pre : Initial w e sig b start i x)
    (first : Part w e sig i x k a) (regs : a.cpu.GPR = firstRegs (view x))
    (clock : LinkClock.Called w e sig 0x2091d5 k a l z)
    (tail : Part w e sig l z j y) (ip : y.cpu.RIP = 0x2091e9)
    (endRegs : y.cpu.GPR = scanRegs z.cpu.GPR) (zero : Drain.word y = 0) :
    Entered w e sig b start i x j y := by
  have part := (first.trans (Part.clock clock)).trans tail
  have after : KeepsRegs [0,1,2,3,6] a.cpu.GPR y.cpu.GPR :=
    (clock.keep.mono (by intro t ht; simp at ht ⊢; omega)).trans
      ((scanKeep endRegs).mono (by intro t ht; simp at ht ⊢; omega))
  have keep : KeepsRegs [0,1,2,3,6,12,13] x.cpu.GPR y.cpu.GPR :=
    ((firstKeep regs).mono (by intro t ht; simp at ht ⊢; omega)).trans
      (after.mono (by intro t ht; simp at ht ⊢; omega))
  obtain ⟨run,paid⟩ := pre.state.throughQuiet part.path
  obtain ⟨cov,actual,_⟩ := part.path.traced pre.actual pre.covered
  have hist := pre.history.extend run.trace pre.actual pre.covered
  have saved := Drain.Saved.zero actual cov hist run.state zero
  have init := Ack.Settled.zero saved (paid.trans pre.paid)
  have ax : y.cpu.GPR[0].toNat = 0 := by simp [endRegs,scanRegs,clearRegs]
  have bx : y.cpu.GPR[3].toNat = 0 := by simp [endRegs,scanRegs,clearRegs]
  have r12 : a.cpu.GPR[12] = bump 0 := by rw [regs,firstRegs,Vector.getElem_set_self] <;> rfl
  refine ⟨part,keep,(after 13 (by decide) (by decide)).trans (maskValue regs),
    ⟨⟨part.ready,ip,(keep 5 (by decide) (by decide)).trans pre.bp,
      (keep 15 (by decide) (by decide)).trans pre.base,
      (keep 14 (by decide) (by decide)).trans pre.bar,ax,bx,by simp [endRegs,scanRegs],
      (congrArg Ena.Device.resetting run.same).trans pre.active,groupsAfter run.same pre.groups,init⟩,
     (keep 4 (by decide) (by decide)).trans pre.sp,?_,
     (after 12 (by decide) (by decide)).trans r12,by decide,by decide⟩⟩
  rw [part.frequency]
  exact pre.nz

theorem entryPlan (he : EnvValid c6iMetalLayout e) (pre : Initial w e sig b start i x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 27 i x
      (Entered w e sig b start i x) := by
  have init := beginGuard (v := view x) pre.pc
  apply (runPart (sig := sig) (i := i) he pre.ready init (resultFrame w _)).bind (m := 24)
  rintro k a ⟨first,pc,regs,_⟩
  have eq := firstKeep (x := x) (a := a) regs
  have freq : NanoTime.mhz a.cpu.external ≠ 0 := by rw [first.frequency]; exact pre.nz
  have sp := (eq 4 (by decide) (by decide)).trans pre.sp
  apply (LinkClock.initial (sig := sig) (i := k) he first.ready pc sp freq).bind (m := 5)
  intro l z clock
  have bp := (clock.keep 5 (by decide) (by decide)).trans ((eq 5 (by decide) (by decide)).trans pre.bp)
  have tail := setupGuard (v := view z) clock.pc bp
  apply (runPart (sig := sig) (i := l) he clock.ready tail (setupFrame w (view z))).weaken
  rintro j y ⟨last,rip,done,fr⟩
  exact enter pre first regs clock last rip done (setupZero (view z) last.ready.cpu.world fr)

end Kernel.Proofs.Direct.NicBar.LinkPoll
