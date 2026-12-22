import Kernel.Proofs.NicBarHeaderBranch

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

structure Start (p : Addr) (op : UInt8) (h : Nat) (up : Bool) (x : PlatformState) : Prop where
  pc : x.cpu.RIP = p
  bp : x.cpu.GPR[5] = 0x123ffd0
  count : x.cpu.GPR[counter op].toNat = h
  base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase
  state : EventState h up x

structure Owner (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Addr) (op : UInt8) (h : Nat) (up : Bool)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  pc : y.cpu.RIP = checkPc p
  keep : KeepsRegs [2,7,8] x.cpu.GPR y.cpu.GPR
  count : y.cpu.GPR[counter op].toNat = h
  index : y.cpu.GPR[7].toNat = h%16
  control : ControlRun h up e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  string : StringStep x y
  frame : Frame (Resume.StableByte w) x.cpu.external y.cpu.external
  path : ∃ k a, GroupSpan w e sig i x k a ∧ NicAdmin.LoadResult w e sig (ownerPc p) ownerOp k a j y
  sample : ∃ t s o, i ≤ t ∧ j = t+1 ∧ ControlRun h up e sig i x t s ∧
    NicAdmin.LoadWitness w e sig (ownerPc p) ownerOp t s y o ∧
    s.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase ∧ s.cpu.GPR[2].toNat = 64*(h%16) ∧
    y.cpu.GPR[8].toNat = (ramReadByte s.cpu.external (eventDst h + 4)).toNat ∧
    (¬ busy op y.cpu.GPR → s.nic.dev.ctrl.produced = h)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p : Addr} {op : UInt8} {h i j k : Nat} {up : Bool} {b x y a : PlatformState}

theorem Owner.rx (out : Owner w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : RunService.BootRx e sig b j y := by
  obtain ⟨_,_,before,read⟩ := out.path
  exact (before.rx rx).load read

theorem Owner.published (out : Owner w e sig p op h up i x j y)
    (hit : busy op y.cpu.GPR) :
    h < y.nic.dev.ctrl.produced ∧
      (y.cpu.GPR[8].setWidth 8).toNat = (ramReadByte y.cpu.external (eventDst h + 4)).toNat := by
  obtain ⟨_,_,_,_,_,run,wit,base,index,_⟩ := out.sample
  unfold busy at hit
  rw [out.count] at hit
  exact run.state.sampledOwner wit base index hit

omit [Kernel.Proofs.NetworkConfig] in
private theorem before_index (a : Start p op h up x)
    (regs : y.cpu.GPR = addressed (indexed op x.cpu.GPR)) :
    y.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase ∧ y.cpu.GPR[2].toNat = 64*(h%16) := by
  have idx := (indexed_slot op x.cpu.GPR).trans (congrArg (· % 16) a.count)
  rw [regs]
  refine ⟨(addressed_keep _ 15 (by decide) (by decide)).trans
    ((indexed_keep _ _ 15 (by decide) (by decide)).trans a.base),?_⟩
  rw [addressed_slot (r := indexed op x.cpu.GPR) (by omega),idx]

private theorem ownerAfter (code : Sites p op) (pre : Start p op h up x)
    (part : GroupSpan w e sig i x k a) (regs : a.cpu.GPR = addressed (indexed op x.cpu.GPR))
    (read : NicAdmin.LoadResult w e sig (ownerPc p) ownerOp k a j y) :
    Owner w e sig p op h up i x j y := by
  obtain ⟨t,s,o,rfl,pauses,mt,_,wit⟩ := read.last
  have atRead : s.cpu.GPR = addressed (indexed op x.cpu.GPR) := mt.regs.trans regs
  obtain ⟨base,index⟩ := before_index (y := s) pre atRead
  obtain ⟨ip,res⟩ := ownerLoad wit base index
  have keep : KeepsRegs [2,7,8] x.cpu.GPR y.cpu.GPR := by
    intro n hn ne
    simp at ne
    rw [res,Vector.getElem_set_ne _ _ (by omega),atRead,
      addressed_keep _ n hn (by simp; omega),indexed_keep _ _ n hn (by simp; omega)]
  have same : y.cpu.GPR[counter op].toNat = h := by
    have off : (counter op).val ∉ [2,7,8] := by rcases code.which with rfl|rfl <;> decide
    exact (congrArg BitVec.toNat (keep _ (counter op).isLt off)).trans pre.count
  have sample : y.cpu.GPR[8].toNat = (ramReadByte s.cpu.external (eventDst h + 4)).toNat := by
    rw [res,Vector.getElem_set_self]
    exact loadedNat (ramReadByte s.cpu.external (eventDst h + 4)).toBitVec (by decide)
  obtain ⟨early,credit⟩ := pre.state.throughQuiet part.path
  obtain ⟨later,paid⟩ := early.state.load read
  have path := part.path.trans (pauses.map fun _ _ _ _ _ pause => pause.quiet)
  have untilRead := (pre.state.throughQuiet path).1
  have le := path.fold (fun j _ => i ≤ j) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  refine ⟨NicAdmin.ready_load part.ready read,ip,keep,same,?_,early.trans later,paid.trans credit,
    part.string.trans (StringStep.load read (fun _ _ => rfl)),part.frame.trans read.frame,
    ⟨k,a,part,read⟩,t,s,o,le,rfl,untilRead,wit,base,index,sample,?_⟩
  · rw [res,Vector.getElem_set_ne _ _ (by decide),atRead,
      addressed_keep _ 7 (by decide) (by decide),indexed_slot,pre.count]
  · intro empty
    unfold busy at empty
    rw [sample,same] at empty
    have owner := untilRead.state.ring.owner
    have used := untilRead.state.ring.used
    unfold eventPhase at owner
    omega

theorem Sites.readOwner (code : Sites p op) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (pre : Start p op h up x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 5 i x
      (Owner w e sig p op h up i x) := by
  have cert := code.beforeOwner (x := view x) pre.pc
  apply (groupRegisters (sig := sig) (i := i) he ready cert.direction
    (fun _ out => out.2.2)).bind (m := 1)
  rintro k a ⟨part,v,⟨ip,regs,_⟩,mt⟩
  obtain ⟨base,index⟩ := before_index (y := a) pre (mt.regs.trans regs)
  have read := code.owner.planPC (sig := sig) (i := k) he part.ready.toReady part.ready.dmaBacked
    (mt.pc.trans ip) (ownerGuardAt base index) code.ownerSafe
  exact (read.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inl chk.1)),chk.2⟩)).weaken
      (fun res => ownerAfter code pre part (mt.regs.trans regs) res)

end Kernel.Proofs.Direct.NicBar.Header
