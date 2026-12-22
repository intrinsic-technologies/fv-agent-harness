import Kernel.Proofs.VisitWaitFreshReturn
import Kernel.Proofs.ScheduleRunParkLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.SysTransition (OutsideCall CodeCheck waitActual waitState)
open SlotModel.Schedule (stateWord)
open SlotModel.ProcessRun (fdBytes same_entry)
open ProcessRun (field field_load lm RoleStep RoleBytes)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c d : PlatformState} {k l t : Nat} {i v : Fin 16} {C : Prop} {o : StepObs}
  {x y : View} {m : Ram} {q : Addr}

theorem BodyTick.parent (hit : BodyTick w e sig b C i k a c o) (hw : valid w)
    (prior : ServiceParent a.cpu.external) : ServiceParent c.cpu.external := by
  have chk := hit.raw
  rcases chk.1.2.1 with tame | ⟨r,f⟩
  · exact prior.frame (CodeCheck.roles hw ⟨⟨chk.1.1,⟨tame.1,chk.1.2.2⟩⟩,chk.2⟩)
  rcases f.2.1 with ⟨_,clear⟩ | ⟨old,parent⟩
  · apply prior.store clear (by decide)
    intro used
    exact (used ((field_load c r (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (RoleStep.release clear).2))).elim
  apply prior.store parent (by decide)
  intro used
  have same : SlotModel.Kill.stateWord c.cpu.external r = SlotModel.Kill.stateWord a.cpu.external r :=
    SlotModel.Kill.fieldEq (parent.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide))))
      (by decide)
  exact (used (same.trans old)).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem farFilter (hp : Window 0x62a9c0 22 q) : Far i m q := by
  have inp := ScanLog.input (parkFilterScan hp)
  unfold Window at hp
  refine far_low inp ?_ (.inl (by omega)) fun v => by have := v.isLt; omega
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem farDescriptors (hp : fdBytes v q) : Far i m q := by
  unfold fdBytes Window at hp
  exact far_rec v (by omega) (by omega) (.inr (by omega)) (.inl (by omega))

theorem replyOutside (rep : SlotModel.SysTransition.Reply v (view c))
    (stride : (view c).regs[15] = SlotModel.Schedule.stride i)
    (out : ReplyPost w e sig v l c t d) :
    Frame (fun p => Inputs p ∧ OutsideCall i p) c.cpu.external d.cpu.external := by
  have eq := stride_injective (rep.stride.symm.trans stride)
  subst v
  obtain ⟨_,_,_,_,_,_,z,_,ram,mt⟩ := out
  refine Frame.trans (m' := z.ram) ?_ (mt.mem.mono fun _ hp => hp.1)
  rw [ram]
  have ra := SlotModel.SysTransition.rax_nat i
  have tf := procTF_nat i
  have hi := i.isLt
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo hi'
  have away := hp.2.1
  unfold OutsideTF Window at away
  rw [tf] at away
  omega

structure WaitMemory (a d : PlatformState) : Prop where
  endpoint : ParkEndpoint a d
  parent : ServiceParent a.cpu.external → ServiceParent d.cpu.external
  saved : field d 0 lm.procStateOff = 2 → ParkSlot 0 a d

theorem waitMemory (hw : valid w)
    (before : Frame (fun p => Inputs p ∧ OutsideCall i p) a.cpu.external h.cpu.external)
    (path : Span e sig (BodyTick w e sig b C i) k h l c)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h (Result w i h) c)
    (after : Frame (fun p => Inputs p ∧ OutsideCall i p) c.cpu.external d.cpu.external)
    (run : stateWord d.cpu.external i = 1) : WaitMemory a d := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,rel,stable⟩ := res
  have stack : Direct.FamilyWait4.Stack 0x123ff18 := .inl rfl
  have mid := waitActual hw stack done sh stable
  have change := waitState hw stack done sh rel
  have keep : Frame (Far i h.cpu.external) a.cpu.external d.cpu.external :=
    (before.mono fun _ hp => ⟨hp.1,hp.2.1⟩).trans
      ((mid.mono fun _ hp => hp.2.2).trans (after.mono fun _ hp => ⟨hp.1,hp.2.1⟩))
  have pre : Frame RoleBytes a.cpu.external h.cpu.external :=
    (FreshKeep.guards (i := i) (before.mono fun _ hp => ⟨hp.1,hp.2.1⟩)).mono fun _ hp => .inr hp
  have post : Frame RoleBytes c.cpu.external d.cpu.external :=
    (FreshKeep.guards (i := i) (after.mono fun _ hp => ⟨hp.1,hp.2.1⟩)).mono fun _ hp => .inr hp
  have last (v : Fin 16) : stateWord d.cpu.external v = stateWord c.cpu.external v :=
    (SlotModel.Kill.role_words post v).1
  refine ⟨⟨keep.mono fun _ hp => farFilter hp,?_,?_⟩,?_,?_⟩
  · have driver := keep.mono (Q := RunService.DriverWord) fun _ hp => far_driver hp
    have same := MacLog.flag_frame (m := a.cpu.external) (r := d.cpu.external)
      (fun j => driver _ (.inr ⟨j,rfl⟩))
    exact fun up down => up (same.trans down)
  · intro dormant v dead f
    have fds : Frame (fdBytes v) a.cpu.external d.cpu.external :=
      keep.mono fun _ hp => farDescriptors hp
    rw [← FsRecovery.entry_number,same_entry fds f,FsRecovery.entry_number]
    apply dormant v
    rw [← (SlotModel.Kill.role_words pre v).1]
    change stateWord d.cpu.external v = 0 ∨ stateWord d.cpu.external v = 3 at dead
    rcases change v with same | ⟨zombie,_⟩
    · rw [last v,same] at dead
      exact dead
    exact .inr zombie
  · intro prior
    have carried := path.fold (fun _ z => ServiceParent z.cpu.external) (prior.frame pre)
      fun _ _ _ _ old _ hit => hit.parent hw old
    exact carried.frame post
  intro wait
  have two : stateWord d.cpu.external 0 = 2 :=
    (field_load d 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec wait)
  have ne : (0 : Fin 16) ≠ i := by
    rintro rfl
    exact absurd (run.symm.trans two) (by decide)
  have nz : stateWord h.cpu.external 0 ≠ 3 := by
    have blocked := (last 0).symm.trans two
    rcases change 0 with same | ⟨_,free⟩
    · rw [← same,blocked]
      decide
    exact absurd (blocked.symm.trans free) (by decide)
  exact ParkSlot.held (keep.mono fun _ hp => far_held ne nz hp)

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
