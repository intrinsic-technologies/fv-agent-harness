import Kernel.Proofs.RunGuardFreshKeepPoll

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def CallerPrivateCwd (i : Fin 16) (p : Addr) : Prop :=
  Window (0x20d210 + 912*i.val + 724) 4 p ∨ CallerPrivate i p

def FreshKeepCwd (i : Fin 16) (p : Addr) : Prop := FreshKeep i p ∧ ¬ CallerPrivateCwd i p

variable {i v : Fin 16} {p : Addr} {m n : Ram}

theorem FreshKeepCwd.guards (fr : Frame (FreshKeepCwd i) m n) : Frame GuardBytes m n := by
  apply fr.mono
  intro p hp
  refine ⟨?_,?_⟩
  · refine keep_low hp.input (hp.outside i) ?_
    rcases hp with cur | ⟨q,field⟩
    · unfold Window at cur; omega
    · unfold Window at field
      have := q.isLt
      omega
  · have := i.isLt
    unfold CallerPrivateCwd CallerPrivate Window
    rcases hp with cur | ⟨q,field⟩
    · unfold Window at cur; omega
    · unfold Window at field
      have := q.isLt
      omega

theorem FreshKeepCwd.driver (fr : Frame (FreshKeepCwd i) m n) : Frame RunService.DriverWord m n := by
  apply fr.mono
  intro p hp
  have rg := hp.range
  refine ⟨⟨hp.input,?_,.inr (.inl rg)⟩,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · have := i.isLt
    unfold CallerPrivateCwd CallerPrivate Window
    omega

theorem FreshKeepCwd.tables (fr : Frame (FreshKeepCwd i) m n) : Frame BootPT.area m n := by
  apply fr.mono
  intro p hp
  have rg := hp
  unfold BootPT.area at rg
  refine ⟨⟨Direct.Inputs.tables hp,?_,.inr (.inr hp)⟩,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · have := i.isLt
    unfold CallerPrivateCwd CallerPrivate Window
    omega

theorem FreshKeepCwd.fx (fr : Frame (FreshKeepCwd i) m n) (v : Fin 16) :
    Frame (FxState.Save.region v) m n := by
  apply fr.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  have := i.isLt
  have := v.isLt
  refine ⟨keep_low (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold CallerPrivateCwd CallerPrivate Window
    by_cases lt : i.val ≤ v.val <;> omega

theorem FreshKeepCwd.word (fr : Frame (FreshKeepCwd i) m n) (v : Fin 16) {off k : Nat}
    (lo : 688 ≤ off) (hi : off + k ≤ 768) (gap : v ≠ i ∨ off + k ≤ 724 ∨ 728 ≤ off) :
    Frame (Window (fieldAddr v off).toNat k) m n := by
  have rd := field_workspace v (off := off) (n := k) (by omega)
  apply fr.mono
  intro p hp
  have inp : Inputs p := .inl (rd.2.2 p hp.1 hp.2)
  have := i.isLt
  have := v.isLt
  have gap' : v.val ≠ i.val ∨ off + k ≤ 724 ∨ 728 ≤ off := gap.imp_left fun ne eq => ne (Fin.ext eq)
  unfold Window at hp
  rw [field_nat v (by omega : off ≤ 912)] at hp
  refine ⟨keep_low inp ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold CallerPrivateCwd CallerPrivate Window
    by_cases lt : i.val ≤ v.val <;> omega

theorem FreshKeepCwd.held (fr : Frame (FreshKeepCwd i) m n) (ne : v ≠ i) :
    Frame (SlotModel.Schedule.HeldBytes v) m n := by
  apply fr.mono
  intro p hp
  have inp := hp.input
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  rcases hp with pt | win
  · have rg := pt
    unfold BootPT.area at rg
    refine ⟨⟨inp,?_,.inr (.inr pt)⟩,?_⟩
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold CallerPrivateCwd CallerPrivate Window
      omega
  · unfold Window at win
    rw [procTF_nat] at win
    refine ⟨keep_low inp ?_ (by omega),?_⟩
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold CallerPrivateCwd CallerPrivate Window
      by_cases lt : i.val ≤ v.val <;> omega

theorem FreshKeepCwd.control (fr : Frame (FreshKeepCwd i) m n) (v : Fin 16) (off : Nat)
    (word : off = 728 ∨ off = 736) :
    memLoad n (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply (FreshKeepCwd.word fr v (off := off) (k := 8) (by omega) (by omega) (.inr (.inr (by omega)))).load
  exact ⟨rd.1,rd.2.1,fun p lo hi => ⟨lo,hi⟩⟩

theorem FreshKeepCwd.owner (fr : Frame (FreshKeepCwd i) m n) :
    SlotModel.Schedule.owner n = SlotModel.Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  have := i.isLt
  refine ⟨keep_low (SlotModel.fpuOwner.2.2 p lo hi).input ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold CallerPrivateCwd CallerPrivate Window
    omega

theorem FreshKeepCwd.mode (fr : Frame (FreshKeepCwd i) m n) (u : Fin 16) :
    memLoad n (SlotModel.Schedule.modeAddr u) 32 = memLoad m (SlotModel.Schedule.modeAddr u) 32 := by
  apply fr.load
  have rd := SlotModel.Schedule.mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro p lo hi
  have := i.isLt
  have := u.isLt
  have inp := (rd.2.2 p lo hi).input
  rw [SlotModel.Schedule.mode_nat] at lo hi
  refine ⟨keep_low inp ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases same : u.val = i.val <;> omega
  · unfold CallerPrivateCwd CallerPrivate Window
    by_cases lt : i.val ≤ u.val <;> omega

theorem FreshKeepCwd.peers {a d : PlatformState}
    (fr : Frame (FreshKeepCwd i) a.cpu.external d.cpu.external)
    (old : Assembly.Slice.PeerState i a) : Assembly.Slice.PeerState i d := by
  refine old.transfer ((FreshKeepCwd.owner fr).trans old.owned) ((FreshKeepCwd.mode fr i).trans old.mode)
    ⟨(FreshKeepCwd.control fr i 728 (.inl rfl)).trans old.active.root,?_,
      old.active.fx.frame (FreshKeepCwd.fx fr i)⟩ ?_
  · rw [FreshKeepCwd.control fr i 736 (.inr rfl)]
    exact old.active.fsLow
  · intro v ne
    exact ⟨FreshKeepCwd.held fr ne,FreshKeepCwd.fx fr v,fun off word => FreshKeepCwd.control fr v off word⟩

theorem resource_keepCwd (hp : Assembly.Slice.ResourceBytes p)
    (away : ¬ Window (0x20d210 + 912*i.val + 724) 4 p) : FreshKeepCwd i p := by
  refine ⟨resource_keep hp,?_⟩
  rintro (cwd | priv)
  · exact away cwd
  · exact (resource_keepW (i := i) hp).2 priv

theorem resourcesCwd {w : InitialWorld} {x y : PlatformState}
    (h : Assembly.Slice.UserResources w x) (tables : FsRun.RuntimeTables w y.cpu.external)
    (back : SlotModel.DwordCompare.Write.Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external)
    (fr : Frame (fun p => Assembly.Slice.ResourceBytes p ∧ ¬ Window (0x20d210 + 912*i.val + 724) 4 p)
      x.cpu.external y.cpu.external)
    (cwd : (memLoad y.cpu.external (fieldAddr i 724) 32).toNat < 256) :
    Assembly.Slice.UserResources w y := by
  have hi := i.isLt
  have prior (v : Fin 16) (live : Transport.live ProcessRun.lm y v) : Transport.live ProcessRun.lm x v := by
    have state : memLoad y.cpu.external (fieldAddr v 688) 32 =
        memLoad x.cpu.external (fieldAddr v 688) 32 := by
      apply fr.load
      unfold Inside
      rw [field_nat v (by decide)]
      have := v.isLt
      exact ⟨by omega,by omega,fun q lo hi' => ⟨.inr ⟨v,.inl ⟨lo,hi'⟩⟩,by
        unfold Window
        by_cases lt : i.val ≤ v.val <;> omega⟩⟩
    have eq : Transport.procField ProcessRun.lm y v ProcessRun.lm.procStateOff =
        Transport.procField ProcessRun.lm x v ProcessRun.lm.procStateOff :=
      UInt32.toBitVec_inj.mp ((ProcessRun.field_load y v (off := 688) (by decide)).symm.trans
        (state.trans (ProcessRun.field_load x v (by decide))))
    unfold Transport.live at live
    rw [eq] at live
    exact live
  refine h.transfer tables back.1 (fr.mono fun q hq => ⟨.inl hq,by unfold Window at hq ⊢; omega⟩)
    back.2 ?_ fun v live => (h.brk v (prior v live)).frame (fr.mono fun q hq => ⟨.inr ⟨v,.inr (.inr hq)⟩,by
      have := v.isLt
      unfold Direct.UserAlloc.brkArea Window at hq
      unfold Window
      by_cases lt : i.val ≤ v.val <;> omega⟩)
  intro v live
  by_cases same : v = i
  · subst same
    exact .inr cwd
  · have ne : v.val ≠ i.val := fun eq => same (Fin.ext eq)
    refine .inl ⟨prior v live,?_⟩
    apply fr.load
    unfold Inside
    rw [field_nat v (by decide)]
    have := v.isLt
    exact ⟨by omega,by omega,fun q lo hi' => ⟨.inr ⟨v,.inr (.inl ⟨lo,hi'⟩)⟩,by
      unfold Window
      by_cases lt : i.val ≤ v.val <;> omega⟩⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
