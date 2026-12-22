import Kernel.Proofs.ProcessPipeCallReadFrame
import Kernel.Proofs.ProcessPipeCallProject
import Kernel.Proofs.FamilyWait4SlotPhysical
import Kernel.Proofs.HighCertBook

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessWaitStatus
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open ProcessPipeCall (target addressKeep readOutside readsTables)
open SlotModel.SysTransition (WaitDone waitActual kept_boot CodeCheck WaitKcS WithRx SlotEdge)
open SlotModel.UserCopy.Bulk (slotStores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {u a c z : PlatformState} {i : Fin 16} {j t : Nat} {S va : Addr} {C : Prop}
  {o : StepObs} {m : Ram} {K : Check}

structure Attempt (i : Fin 16) (a c : PlatformState) : Prop where
  tables : Frame (c6iMetalLayout.slotTables i).contains a.cpu.external c.cpu.external
  outside : Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
    ¬ ProcessView.Buffer a i (view a).regs[2].toNat 4 p) a.cpu.external c.cpu.external
  blocked : c.cpu.GPR[0] = kBlock → Frame (UserState.Reads i) a.cpu.external c.cpu.external

theorem attempt (hw : valid w) (stack : FamilyWait4.Stack S)
    (path : Span e sig
      (CodeCheck (fun _ => False) (target a.cpu.external i (view a).regs[2] 4) w e sig K)
      j a t c)
    (out : SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (fun y => ∃ x, WaitDone S (HighCert.mask w (view a)) i x ∧ HighCert.Shadow w x y) c) :
    Attempt i a c := by
  obtain ⟨_,_,_,_,_,_,y,⟨x,done,sh⟩,rel,stable⟩ := out
  have keep := waitActual (a := a) (c := c) hw stack done sh stable
  refine ⟨keep.mono fun _ hp => kept_boot stack (UserState.PageReads.slot hp).1,
    readOutside hw path,?_⟩
  intro block
  rintro p (slot | page | desc)
  · have ax : x.regs[0] = kBlock := by
      rw [← sh.regs,← rel.regs]
      exact block
    rcases done with ⟨_,ret⟩ | ⟨k,m,_,_,ret,_⟩ | ⟨m,ret,_⟩
    · have safe : ¬ w.inPayload 3 p := fun key =>
        (UserRun.fixed_away (i := i) hw (.inr (.inl key))).1 slot
      have same := FamilyWait4.push_frame stack (HighCert.mask w (view a))
      refine (stable p (SlotModel.NanoTime.slot_outside hw i p slot).1).trans
        ((sh.mem p safe).trans ?_)
      rw [ret.ram,same p (FamilyWait4.range_away stack slot)]
      exact ((HighCert.Shadow.masked w (view a)).mem p safe).symm
    · have eq := congrArg BitVec.toNat (ret.ax.symm.trans ax)
      have bound := (FamilyWait4.pidAt m k).isLt
      rw [BitVec.toNat_setWidth] at eq
      have kb : kBlock.toNat = 2^62 := by decide
      omega
    exact absurd (ret.ax.symm.trans ax) (by decide)
  · exact keep p (kept_boot stack page.1)
  have secure := path.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
    (target a.cpu.external i (view a).regs[2] 4) w e sig) fun _ _ _ _ _ hit =>
      (CodeCheck.control hit).1
  exact (SlotModel.HighCert.TrapSecure.tables secure).fields p desc

omit [Kernel.Proofs.NetworkConfig] in
theorem Attempt.finish (h : Attempt i a c) (tree : UserState.Tree u.cpu.external i)
    (arg : (view a).regs[2] = u.cpu.GPR[6])
    (pre : Frame (UserState.Reads i) u.cpu.external a.cpu.external)
    (post : Frame (UserState.Reads i) c.cpu.external z.cpu.external) :
    ProcessView.Frame i u z (ProcessView.Buffer u i u.cpu.GPR[6].toNat 4) := by
  have tables := ((readsTables pre).trans h.tables).trans (readsTables post)
  refine ⟨tables,fun _ _ _ => addressKeep tree tables,?_⟩
  intro p slot miss
  have away : ¬ ProcessView.Buffer a i (view a).regs[2].toNat 4 p := by
    rw [arg]
    rintro ⟨d,hd,hit⟩
    exact miss ⟨d,hd,(addressKeep tree (readsTables pre)).mpr hit⟩
  exact (post p (.inl slot)).trans ((h.outside p ⟨slot,away⟩).trans (pre p (.inl slot)))

private theorem widenWitness {x : View} {pc : Addr} {op : Form}
    (h : SlotModel.HighCert.TrapWitness (fun _ => False) (target m i va 4)
      w e sig j a c o x pc op) :
    SlotModel.HighCert.TrapWitness (fun _ => False) (slotStores true i)
      w e sig j a c o x pc op := by
  have widen : ∀ p v, target m i va 4 p v → slotStores true i p v := by
    rintro p v ⟨_,_,hit⟩
    exact ⟨rfl,userByteAddress_in_slot hit⟩
  obtain ⟨bus,issued,svc⟩ := h.bus
  exact ⟨h.ready,h.clear,h.site.logMono widen,h.ip,h.same,h.guard,bus,
    ⟨issued.uniform,issued.allowed,fun _ _ mem off => widen _ _ (issued.recorded _ _ mem off),
      issued.raw⟩,svc⟩

private theorem widenSlot
    (h : SlotEdge C (fun _ => False) (target m i va 4) w e sig j a c o) :
    SlotEdge C (fun _ => False) (slotStores true i) w e sig j a c o := by
  intro active
  rcases h active with held | ⟨x,pc,op,step,site⟩ | pause
  · exact .inl held
  · exact .inr (.inl ⟨x,pc,op,widenWitness step,site⟩)
  exact .inr (.inr pause)

theorem widen
    (h : CodeCheck (fun _ => False) (target m i va 4) w e sig
      (WithRx (WaitKcS C (fun _ => False) (target m i va 4) w e sig)) j a c o) :
    CodeCheck (fun _ => False) (slotStores true i) w e sig
      (WithRx (WaitKcS C (fun _ => False) (slotStores true i) w e sig)) j a c o := by
  obtain ⟨⟨⟨step,ctrl⟩,check,rx⟩,skip⟩ := h
  refine ⟨⟨⟨?_,ctrl⟩,?_,rx⟩,skip⟩
  · cases step with
    | pause irq => exact .pause irq
    | issue witness live => exact .issue (widenWitness witness) live
  rcases check with ⟨tame,slot⟩ | ⟨v,free,slot⟩
  · exact .inl ⟨tame,widenSlot slot⟩
  exact .inr ⟨v,free,widenSlot slot⟩

end Kernel.Proofs.Direct.ProcessWaitStatus
