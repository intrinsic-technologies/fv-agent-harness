import Kernel.Proofs.ProcessForkReceipt
import Kernel.Proofs.FamilyForkQueueSuccess

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall ForkNM trapWord)
open Direct.UserImage (acceptable mapped)
open ProcessFiles (ForkCopyFrom)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d f x : PlatformState} {j n h k : Nat} {p c : Fin 16} {ip : Addr} {m r : Ram}

theorem copyRecord (fr : Frame (ForkNM p) m r) :
    Frame (Window (0x20d210+912*p.val+688) 224) m r := by
  intro q hq
  unfold Window at hq
  refine fr q ⟨Workspace.input (.inl (by omega)),?_,SysTransition.scratch_off
    (by omega) (by omega) (by omega)⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem copyCount (fr : Frame (ForkNM p) m r) : mapped r p = mapped m p := by
  apply (copyRecord fr).load
  unfold Inside Window
  rw [Direct.UserImage.counter_nat]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

theorem copyAcceptable (fr : Frame (ForkNM p) m r) (ok : acceptable r p c) :
    acceptable m p c := by
  refine (Direct.UserImage.acceptable_frame c ?_ (copyCount fr)).mp ok
  intro q hq
  have area := UserState.pages_area p q hq
  refine fr q ⟨Inputs.tables area,?_,?_⟩
  · unfold BootPT.area at area
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold BootPT.area at area
    rintro (stack | fx)
    · unfold Window at stack
      omega
    · have := SysTransition.region_nat p fx
      omega

theorem copyVM {out : Ram} (fr : Frame (ForkNM p) m r) (vm : ChildVM r p c out) :
    ChildVM m p c out := by
  have same (off : Nat) (lo : 728 ≤ off) (hi : off ≤ 760) :
      memLoad r (fieldAddr p off) 64 = memLoad m (fieldAddr p off) 64 := by
    apply (copyRecord fr).load
    unfold Inside Window
    rw [field_nat p (by omega)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  refine ⟨vm.root,vm.fs.trans (same 736 (by decide) (by decide)),
    vm.start.trans (same 744 (by decide) (by decide)),
    vm.cur.trans (same 752 (by decide) (by decide)),vm.count.trans (copyCount fr),vm.clear,
    vm.work.trans ?_⟩
  apply (copyRecord fr).load
  unfold Inside Window
  rw [field_nat _ (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

variable [Kernel.Proofs.NetworkConfig]

theorem forkBirth (call : IssuedCall w e sig b j p n ip)
    (src : ForkCopyFrom w e sig b j p ip h x c k f)
    (ok : acceptable (copyRam f.cpu.external) p c)
    (live : ForkLive w (view x).regs p c (view f) (view d))
    (reads : ∀ i, Frame (UserState.Reads i) (traceWith e sig b j).cpu.external f.cpu.external) :
    ForkBirth (traceWith e sig b j) ip p c d := by
  obtain ⟨child,vm,answer,_⟩ := chosenImage src.selected src.copy ok live
  have roles : Frame RoleBytes (traceWith e sig b j).cpu.external f.cpu.external :=
    (ForkNM.guards src.frame).mono fun _ hp => .inr hp
  have fromIssue : InheritSource (traceWith e sig b j).cpu.external p c :=
    ⟨src.diff,src.big,((roles.load (n := 32) (role_inside c (off := 688) (by decide) (by decide))).symm.trans
      src.copy.pre.free),((roles.load (n := 32) (role_inside p (off := 700) (by decide) (by decide))).symm.trans
      src.copy.pre.uid),((roles.load (n := 32) (role_inside p (off := 708) (by decide) (by decide))).symm.trans
      src.copy.pre.fs),((roles.load (n := 32) (role_inside p (off := 712) (by decide) (by decide))).symm.trans
      src.copy.pre.fork)⟩
  have good : acceptable f.cpu.external p c :=
    (call_branch (call_frame f.cpu.external 0x201497) p c).mp ok
  have count : memLoad f.cpu.external 0x20d1f4 32 =
      memLoad (traceWith e sig b j).cpu.external 0x20d1f4 32 := by
    apply src.frame.load
    refine ⟨by decide,by decide,fun q lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨.inr (.inr (.inl (by unfold inData; omega))),?_,SysTransition.scratch_off
      (by omega) (by omega) (by omega)⟩
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have fld := fun (off : Nat) (hi : off + 4 ≤ 912) => (field_load d c (off := off) hi).symm
  have pid : (field d c lm.procPidOff).toBitVec = memLoad d.cpu.external (fieldAddr c 692) 32 :=
    fld 692 (by decide)
  have role : Child d c :=
    ⟨fun zero => child.nonzero (pid.symm.trans (congrArg UInt32.toBitVec zero)),
      UInt32.toBitVec_inj.mp ((fld 700 (by decide)).trans child.uid),
      UInt32.toBitVec_inj.mp ((fld 704 (by decide)).trans child.net),
      UInt32.toBitVec_inj.mp ((fld 708 (by decide)).trans child.fs),
      UInt32.toBitVec_inj.mp ((fld 712 (by decide)).trans child.fork)⟩
  refine ⟨fromIssue,copyAcceptable src.frame good,
    UInt32.toBitVec_inj.mp ((fld 688 (by decide)).trans child.state),role,?_,child.id.trans count,
    answer.trans (congrArg (BitVec.setWidth 64) pid.symm),child.mode,child.valid,copyVM src.frame vm,
    child.counter,?_,?_⟩
  · exact UInt32.toBitVec_inj.mp (((fld 696 (by decide)).trans child.ppid).trans
      ((roles.load (n := 32) (role_inside p (off := 692) (by decide) (by decide))).trans
        (field_load _ p (off := 692) (by decide))))
  · intro u hu
    by_cases ax : u = 14
    · subst u
      rw [ite_eq_left rfl]
      exact child.zero
    rw [ite_eq_right ax,← call.start.origin.regs,← (src.words u hu).read]
    exact child.words u hu ax
  · intro i va byte
    have fromUser (v : Fin 16) : userMappedByte f.cpu.external va byte v ↔
        userMappedByte (traceWith e sig b j).cpu.external va byte v :=
      ((src.selected.image.focus v).value_frame (n := (traceWith e sig b j).cpu.external)
        (fun q hp => (reads v q hp).symm)).symm
    refine (live.values src.selected.ready.world src.diff src.selected.image i va byte).trans ?_
    by_cases eq : i = c
    · rw [ite_eq_left eq]
      constructor
      · rintro (⟨_,_,v⟩ | ⟨bad,_⟩)
        · exact (fromUser p).mp v
        · exact (bad ⟨eq,good⟩).elim
      · exact fun v => .inl ⟨eq,good,(fromUser p).mpr v⟩
    · rw [ite_eq_right eq]
      constructor
      · rintro (⟨same,_⟩ | ⟨_,v⟩)
        · exact (eq same).elim
        · exact (fromUser i).mp v
      · exact fun v => .inr ⟨fun h => eq h.1,(fromUser i).mpr v⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
