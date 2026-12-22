import Kernel.Proofs.FlowCertTransportEarlyBranch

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

early_guard_full Kernel.Proofs.Direct.NicBar.Header.Sites.beforeOwner

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p : Addr} {op : UInt8} {up : Bool}

theorem beforeOwnerIndex (a : Start p op h up x)
    (regs : y.cpu.GPR = addressed (indexed op x.cpu.GPR)) :
    y.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase ∧ y.cpu.GPR[2].toNat = 64*(h%16) := by
  have idx := (indexed_slot op x.cpu.GPR).trans (congrArg (· % 16) a.count)
  rw [regs]
  refine ⟨(addressed_keep _ 15 (by decide) (by decide)).trans
    ((indexed_keep _ _ 15 (by decide) (by decide)).trans a.base),?_⟩
  rw [addressed_slot (r := indexed op x.cpu.GPR) (by omega),idx]

variable [Kernel.Proofs.NetworkConfig]

theorem ownerAfterLoad (code : Sites p op) (pre : Start p op h up x)
    (part : GroupSpan w e sig i x k a) (regs : a.cpu.GPR = addressed (indexed op x.cpu.GPR))
    (read : NicAdmin.LoadResult w e sig (ownerPc p) ownerOp k a j y) :
    Owner w e sig p op h up i x j y := by
  obtain ⟨t,s,o,rfl,pauses,mt,_,wit⟩ := read.last
  have atRead : s.cpu.GPR = addressed (indexed op x.cpu.GPR) := mt.regs.trans regs
  obtain ⟨base,index⟩ := beforeOwnerIndex (y := s) pre atRead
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

theorem readOwnerKept (code : Sites p op) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (pre : Start p op h up x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 5 i x
      (Owner w e sig p op h up i x) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.Header.Sites.beforeOwner (x := view x) code pre.pc
  apply (groupRegistersKept (sig := sig) (i := i) he ready cert.direction
    (fun _ out => out.2.2)).bind (m := 1)
  rintro k a ⟨part,v,⟨ip,regs,_⟩,mt⟩
  obtain ⟨base,index⟩ := beforeOwnerIndex (y := a) pre (mt.regs.trans regs)
  have read := loadPlan code.owner (sig := sig) (i := k) he part.ready.toReady part.ready.dmaBacked
    (mt.pc.trans ip) (ownerGuardAt base index)
    (loadOutside code.owner code.ownerSafe (by decide) (by decide))
  exact (read.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr (.inr (.inl chk.logged.1))))).weaken
      (fun res => ownerAfterLoad code pre part (mt.regs.trans regs) res)

end Kernel.Proofs.Direct.NetRun.Early
