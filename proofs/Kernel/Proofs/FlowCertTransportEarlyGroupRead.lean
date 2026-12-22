import Kernel.Proofs.FlowCertTransportEarlyOwnerTest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open NicBar.Header
open EntryRestore.Handoff (quietES)
open EntryRestore.Nic.Link (counter)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p : Addr} {op : UInt8} {up : Bool}

theorem groupIndexKept (pre : Start p op h up x) (out : Probe w e sig p op h up i x k a)
    (regs : z.cpu.GPR = addressed a.cpu.GPR) :
    z.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase ∧ z.cpu.GPR[2].toNat = 64*(h%16) := by
  rw [regs]
  refine ⟨(addressed_keep _ 15 (by decide) (by decide)).trans
    ((out.keep 15 (by decide) (by decide)).trans pre.base),?_⟩
  have small : a.cpu.GPR[7].toNat < 16 := by rw [out.index]; omega
  rw [addressed_slot small,out.index]

theorem groupAfterLoad (code : Sites p op) (pre : Start p op h up x)
    (out : Probe w e sig p op h up i x k a) (used : h < a.nic.dev.ctrl.produced)
    (flags : (a.cpu.GPR[8].setWidth 8).toNat = (ramReadByte a.cpu.external (eventDst h + 4)).toNat)
    (part : GroupSpan w e sig k a l z) (regs : z.cpu.GPR = addressed a.cpu.GPR)
    (load : NicAdmin.LoadResult w e sig (groupPc p) groupOp l z j y) :
    GroupRead w e sig p op h up k a j y := by
  obtain ⟨t,s,o,rfl,pauses,mt,_,wit⟩ := load.last
  have atRead : s.cpu.GPR = addressed a.cpu.GPR := mt.regs.trans regs
  obtain ⟨base,index⟩ := groupIndexKept (z := s) pre out atRead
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

theorem readGroupKept (code : Sites p op) (he : EnvValid c6iMetalLayout e)
    (pre : Start p op h up x) (out : Probe w e sig p op h up i x k a)
    (ip : a.cpu.RIP = busyPc p) (used : h < a.nic.dev.ctrl.produced)
    (flags : (a.cpu.GPR[8].setWidth 8).toNat = (ramReadByte a.cpu.external (eventDst h + 4)).toNat) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 3 k a
      (GroupRead w e sig p op h up k a) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.Header.scaleGuard (x := view a) code.again code.repeatScale ip
  apply (groupRegistersKept (sig := sig) (i := k) he out.ready cert.direction
    (fun _ post => post.2.2)).bind (m := 1)
  rintro l z ⟨part,v,⟨pc,regs,_⟩,mt⟩
  obtain ⟨base,index⟩ := groupIndexKept (z := z) pre out (mt.regs.trans regs)
  have load := loadPlan code.group (sig := sig) (i := l) he part.ready.toReady part.ready.dmaBacked
    (mt.pc.trans pc) (groupGuardAt base index)
    (loadOutside code.group code.groupSafe (by decide) (by decide))
  exact (load.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr (.inr (.inl chk.logged.1))))).weaken
      (fun res => groupAfterLoad code pre out used flags part (mt.regs.trans regs) res)

end Kernel.Proofs.Direct.NetRun.Early
