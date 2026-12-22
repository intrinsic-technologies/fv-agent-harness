import Kernel.Proofs.NicBarHeaderDecision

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

structure GroupRead (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Addr) (op : UInt8) (h : Nat) (up : Bool)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  keep : KeepsRegs [2,9] x.cpu.GPR y.cpu.GPR
  control : ControlRun h up e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  string : StringStep x y
  frame : Frame (Resume.StableByte w) x.cpu.external y.cpu.external
  path : ∃ l z, GroupSpan w e sig i x l z ∧ NicAdmin.LoadResult w e sig (groupPc p) groupOp l z j y
  input : GroupInput (checkGroupPc p) op h up y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p : Addr} {op : UInt8} {h i j k l : Nat} {up : Bool} {b x y a z : PlatformState}

theorem GroupRead.rx (out : GroupRead w e sig p op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : RunService.BootRx e sig b j y := by
  obtain ⟨_,_,before,read⟩ := out.path
  exact (before.rx rx).load read

private theorem groupIndex (pre : Start p op h up x) (out : Probe w e sig p op h up i x k a)
    (regs : z.cpu.GPR = addressed a.cpu.GPR) :
    z.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase ∧ z.cpu.GPR[2].toNat = 64*(h%16) := by
  rw [regs]
  refine ⟨(addressed_keep _ 15 (by decide) (by decide)).trans
    ((out.keep 15 (by decide) (by decide)).trans pre.base),?_⟩
  have small : a.cpu.GPR[7].toNat < 16 := by rw [out.index]; omega
  rw [addressed_slot small,out.index]

private theorem groupAfter (code : Sites p op) (pre : Start p op h up x)
    (out : Probe w e sig p op h up i x k a) (used : h < a.nic.dev.ctrl.produced)
    (flags : (a.cpu.GPR[8].setWidth 8).toNat = (ramReadByte a.cpu.external (eventDst h + 4)).toNat)
    (part : GroupSpan w e sig k a l z) (regs : z.cpu.GPR = addressed a.cpu.GPR)
    (load : NicAdmin.LoadResult w e sig (groupPc p) groupOp l z j y) :
    GroupRead w e sig p op h up k a j y := by
  obtain ⟨t,s,o,rfl,pauses,mt,_,wit⟩ := load.last
  have atRead : s.cpu.GPR = addressed a.cpu.GPR := mt.regs.trans regs
  obtain ⟨base,index⟩ := groupIndex (z := s) pre out atRead
  obtain ⟨ip,res⟩ := groupLoad wit base index
  have keep : KeepsRegs [2,9] a.cpu.GPR y.cpu.GPR := by
    intro n hn ne
    simp at ne
    rw [res,Vector.getElem_set_ne _ _ (by omega),atRead,addressed_keep _ n hn (by simp; omega)]
  have off : (counter op).val ∉ [2,9] := by rcases code.which with rfl|rfl <;> decide
  have state := out.control.state
  obtain ⟨early,credit⟩ := state.throughQuiet part.path
  obtain ⟨later,paid⟩ := early.state.load load
  have run := early.trans later
  have path := part.path.trans (pauses.map fun _ _ _ _ _ pause => pause.quiet)
  have atT := (state.throughQuiet path).1
  have value : y.cpu.GPR[9].toNat = (ramReadU16 s.cpu.external (eventDst h)).toNat := by
    rw [res,Vector.getElem_set_self]
    exact loadedNat (ramReadU16 s.cpu.external (eventDst h)).toBitVec (by decide)
  refine ⟨NicAdmin.ready_load part.ready load,keep,run,paid.trans credit,
    part.string.trans (StringStep.load load (fun _ _ => rfl)),part.frame.trans load.frame,
    ⟨l,z,part,load⟩,ip,(keep 5 (by decide) (by decide)).trans
      ((out.keep 5 (by decide) (by decide)).trans pre.bp),
    (congrArg BitVec.toNat (keep _ (counter op).isLt off)).trans out.count,?_,
    (congrArg BitVec.toNat (keep 7 (by decide) (by decide))).trans out.index,
    run.state,(run.slot used).1,?_,?_⟩
  · rw [res,Vector.getElem_set_ne _ _ (by decide),base]
  · rw [value,(atT.header state used).2,(run.header state used).2]
  · rw [keep 8 (by decide) (by decide),(run.header state used).1]
    exact flags

theorem Sites.readGroup (code : Sites p op) (he : EnvValid c6iMetalLayout e)
    (pre : Start p op h up x) (out : Probe w e sig p op h up i x k a)
    (ip : a.cpu.RIP = busyPc p) (used : h < a.nic.dev.ctrl.produced)
    (flags : (a.cpu.GPR[8].setWidth 8).toNat = (ramReadByte a.cpu.external (eventDst h + 4)).toNat) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 3 k a
      (GroupRead w e sig p op h up k a) := by
  have cert := scaleGuard (x := view a) code.again code.repeatScale ip
  apply (groupRegisters (sig := sig) (i := k) he out.ready cert.direction
    (fun _ post => post.2.2)).bind (m := 1)
  rintro l z ⟨part,v,⟨pc,regs,_⟩,mt⟩
  obtain ⟨base,index⟩ := groupIndex (z := z) pre out (mt.regs.trans regs)
  have load := code.group.planPC (sig := sig) (i := l) he part.ready.toReady part.ready.dmaBacked
    (mt.pc.trans pc) (groupGuardAt base index) code.groupSafe
  exact (load.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inl chk.1)),chk.2⟩)).weaken
      (fun res => groupAfter code pre out used flags part (mt.regs.trans regs) res)

end Kernel.Proofs.Direct.NicBar.Header
