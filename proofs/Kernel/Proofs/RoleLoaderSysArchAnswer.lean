import Kernel.Proofs.RoleLoaderSysArchSteps
import Kernel.Proofs.AssemblyRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (lm field fieldAddr field_load field_nat)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open SlotModel.SysTransition (IssuedCall OutsideCall AtSchedule slotNum raxCell pushed rax_nat)
open SlotModel.SysArch (CalledKeep Good Bad)
open Assembly (Here)
open Assembly.Slice (CheckedTick LaterUser PeerState PeerFrame UserResources ResourceBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f : PlatformState} {j n q : Nat} {i : Fin 16} {ip : Addr}

def OuterKeep (i : Fin 16) (p : Addr) : Prop :=
  Inputs p ∧ OutsideCall i p ∧ CalledKeep i p

omit [Kernel.Proofs.NetworkConfig] in
theorem outer_of {p : Addr} (inp : Inputs p) (out : OutsideCall i p)
    (fs : p.toNat < 0x20d210 + 912*i.val + 736 ∨ 0x20d210 + 912*i.val + 744 ≤ p.toNat)
    (st : p.toNat < 0x123ff08 ∨ 0x123ff10 ≤ p.toNat) : OuterKeep i p := by
  have tail := out.2.1
  refine ⟨inp,out,?_,?_⟩
  · unfold Window
    omega
  · unfold Window at tail ⊢
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem outer_rec {p : Addr} (lo : 0x20d000 ≤ p.toNat) (hi : p.toNat < 0x629300)
    (out : OutsideCall i p)
    (fs : p.toNat < 0x20d210 + 912*i.val + 736 ∨ 0x20d210 + 912*i.val + 744 ≤ p.toNat) :
    OuterKeep i p :=
  outer_of (FsRun.Records.input ⟨lo,hi⟩) out fs (by omega)

theorem AtAnswer.outer (h : AtAnswer w e sig b j i ip q f) :
    Frame (OuterKeep i) (traceWith e sig b j).cpu.external f.cpu.external := by
  obtain ⟨_,a,y0,src,f0,fr,_⟩ := h.parts
  rintro p ⟨inp,out,kp⟩
  have nr : ¬ Window (raxCell i).toNat 8 p := by
    have tf := out.1
    unfold OutsideTF Window at tf
    rw [procTF_nat] at tf
    unfold Window
    rw [rax_nat]
    omega
  have sp : y0.regs[4] - 8 = 0x123ff10 := by rw [f0.spAt]; rfl
  have push : Frame (OutsideCall i) y0.ram (pushed y0) := by
    unfold pushed
    rw [sp]
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
    intro r hr lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact hr.2.1 ⟨by omega,by omega⟩
  exact (fr p ⟨inp,kp,nr⟩).trans ((push p out).trans ((f0.frame p out).trans (src.frame p inp)))

section Keep
variable {m m' : Ram} (fr : Frame (OuterKeep i) m m')
include fr

omit [Kernel.Proofs.NetworkConfig] in
theorem controlKeep (v : Fin 16) (off : Nat) (word : off = 728 ∨ off = 736)
    (ok : v ≠ i ∨ off = 728) :
    memLoad m' (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64 := by
  have := i.isLt
  have := v.isLt
  have fa := field_nat v (off := off) (by omega)
  have diff : v.val ≠ i.val ∨ off = 728 := ok.imp (fun ne eq => ne (Fin.ext eq)) id
  apply fr.load
  refine ⟨by rw [fa]; omega,by rw [fa]; omega,?_⟩
  intro p lo hi
  rw [fa] at lo hi
  refine outer_rec (by omega) (by omega) ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem fxKeep (v : Fin 16) : Frame (FxState.Save.region v) m m' := by
  apply fr.mono
  intro p hp
  have := i.isLt
  have := v.isLt
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  refine outer_rec (by omega) (by omega) ?_ ?_
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases le : i.val ≤ v.val <;> omega
  · by_cases le : i.val ≤ v.val <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem heldKeep (v : Fin 16) (ne : v ≠ i) : Frame (SlotModel.Schedule.HeldBytes v) m m' := by
  apply fr.mono
  intro p hp
  have inp := hp.input
  have := i.isLt
  have := v.isLt
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  unfold SlotModel.Schedule.HeldBytes BootPT.area Window at hp
  rw [procTF_nat] at hp
  refine outer_of inp ?_ (by omega) (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem tableKeep : Frame FsRun.TableBytes m m' := by
  apply fr.mono
  intro p hp
  have away := hp.away i
  have rc := hp.records
  exact outer_rec rc.1 rc.2 (hp.call i) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem resourceKeep : Frame ResourceBytes m m' := by
  apply fr.mono
  intro p hp
  have rc := hp.records
  have out := hp.call i
  have := i.isLt
  refine outer_rec rc.1 rc.2 out ?_
  unfold ResourceBytes UserAlloc.brkArea Window at hp
  rcases hp with hp | ⟨v,hp⟩
  · omega
  · have := v.isLt
    by_cases eq : v.val = i.val <;> omega

end Keep

theorem AtAnswer.selected (h : AtAnswer w e sig b j i ip q f) : SlotModel.Selected w e i f := by
  obtain ⟨_,_,_,_,_,sel,_⟩ := h.run
  exact sel

theorem AtAnswer.data (h : AtAnswer w e sig b j i ip q f) : UserAccess.OrdinaryData f.cpu := by
  obtain ⟨_,_,wr,_,_,_,_,data2,_⟩ := h.run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,post⟩ := wr.run
  exact data2.ordinary post.data

theorem AtAnswer.conditions (h : AtAnswer w e sig b j i ip q f) : UserRun.Conditions w sig q f := by
  obtain ⟨l,c,wr,path2,hi2,selF,_⟩ := h.run
  obtain ⟨_,a,_,d,_,_,src,_,path,_,sel0,_,_,_,_,_,_,post⟩ := wr.run
  have hw : valid w := sel0.ready.world
  have tables : UserRun.TableFrame a f :=
    ((UserRun.TableFrame.block
        (SlotModel.SysTransition.RequestStep.path (SlotModel.SysTransition.History.Step.path path))).trans
      (UserRun.TableFrame.stable hw post.stable)).trans
      (UserRun.TableFrame.block
        (SlotModel.SysTransition.RequestStep.path (SlotModel.SysTransition.History.Step.path path2)))
  have last := (SlotModel.SysTransition.RequestStep.path
      (SlotModel.SysTransition.History.Step.path path2)).fold
    (fun u z => l < u → UserRun.Prior sig u z) (fun lt => absurd lt (Nat.lt_irrefl _))
    (fun _ _ _ _ _ _ chk _ => .kernel chk)
  have mx : f.cpu.MXCSR = a.cpu.MXCSR :=
    (SlotModel.SysTransition.History.Step.mxcsrEq path2).trans
      (post.mxcsr.trans (SlotModel.SysTransition.History.Step.mxcsrEq path))
  refine ⟨⟨selF.ready.present,selF.ready.precise⟩,⟨?_,?_,?_⟩,last (by omega),
    tables.gdt src.conditions.gdt⟩
  · rw [selF.kernel.ss]; rfl
  · rw [selF.kernel.ss]; rfl
  · rw [mx]; exact src.conditions.mxcsr

theorem AtAnswer.fs (h : AtAnswer w e sig b j i ip q f) : ProcessRun.FsBound f.cpu.external i := by
  obtain ⟨_,c,wr,_,_,_,_,_,y,⟨_,ram⟩,my⟩ := h.run
  obtain ⟨_,_,_,_,z,_,_,_,_,_,sel0,_,_,tb,mt,_,_,post⟩ := wr.run
  obtain ⟨u,t',_,atb,args⟩ := tb
  have := i.isLt
  have zram : z.ram = SlotModel.ProcessRun.archCalledRam u.regs u.ram i := args.mem.trans atb.ram
  have low : u.regs[2].toNat < 2^47 := by rw [← atb.arg]; exact atb.low
  have inp : ∀ p, ProcessRun.FsBytes i p → Inputs p := by
    intro p hp
    unfold ProcessRun.FsBytes Window at hp
    exact FsRun.Records.input ⟨by omega,by omega⟩
  have stack : Frame (ProcessRun.FsBytes i) (SlotModel.ProcessRun.archRam u.regs u.ram i)
      (SlotModel.ProcessRun.archCalledRam u.regs u.ram i) := by
    unfold SlotModel.ProcessRun.archCalledRam
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_) (by decide) ?_
    all_goals
      intro p hp lo hi
      simp only [BitVec.reduceToNat] at lo hi
      unfold ProcessRun.FsBytes Window at hp
      omega
  have toC : Frame (ProcessRun.FsBytes i) z.ram c.cpu.external := fun p hp =>
    (post.stable p (Direct.Inputs.stable sel0.ready.world (inp p hp))).trans (mt.mem p (inp p hp))
  have toY : Frame (ProcessRun.FsBytes i) c.cpu.external y.ram := by
    rw [ram]
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by rw [rax_nat]; omega) ?_
    intro p hp lo hi
    rw [rax_nat] at lo hi
    unfold ProcessRun.FsBytes Window at hp
    omega
  have b0 : ProcessRun.FsBound (SlotModel.ProcessRun.archRam u.regs u.ram i) i :=
    ProcessRun.FsBound.write low
  have b1 := b0.frame stack
  rw [← zram] at b1
  exact ((b1.frame toC).frame toY).frame (my.mem.mono fun p hp => inp p hp)

theorem AtAnswer.counters (h : AtAnswer w e sig b j i ip q f) (call : IssuedCall w e sig b j i n ip) :
    Frame RunService.CounterBytes (traceWith e sig b (j+1)).cpu.external f.cpu.external := by
  intro p hp
  have inp := RunService.counter_input hp
  unfold RunService.CounterBytes Window at hp
  refine (h.outer p (outer_of inp ?_ (by omega) (by omega))).trans (call.call.frame p inp).symm
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem AtAnswer.currentWord (h : AtAnswer w e sig b j i ip q f)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i) :
    SlotModel.Schedule.current f.cpu.external = (slotNum i).setWidth 32 := by
  have := i.isLt
  have eq : memLoad f.cpu.external 0x20d1f0 32 =
      memLoad (traceWith e sig b j).cpu.external 0x20d1f0 32 := by
    apply h.outer.load
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine outer_rec (by omega) (by omega) ?_ (by omega)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  rw [SlotModel.SysTransition.current_load,SlotModel.SysTransition.current_load] at eq
  change memLoad f.cpu.external 0x20d1f0 32 = _
  rw [SlotModel.SysTransition.current_load,eq,src.current]
  exact (by decide +kernel : ∀ v : Fin 16,
    v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i

theorem AtAnswer.runWord (h : AtAnswer w e sig b j i ip q f)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i) :
    SlotModel.Schedule.stateWord f.cpu.external i = 1 := by
  have := i.isLt
  have fa := field_nat i (off := 688) (by decide)
  have eq : memLoad f.cpu.external (fieldAddr i 688) 32 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr i 688) 32 := by
    apply h.outer.load
    refine ⟨by rw [fa]; omega,by rw [fa]; omega,?_⟩
    intro p lo hi
    rw [fa] at lo hi
    refine outer_rec (by omega) (by omega) ?_ (by omega)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  exact (eq.trans (field_load _ i (off := 688) (by decide))).trans
    (congrArg UInt32.toBitVec src.runnable)

theorem AtAnswer.peers (h : AtAnswer w e sig b j i ip q f)
    (src : LaterUser w e sig b j (traceWith e sig b j) i) : PeerState i f := by
  have o := h.outer
  have old := src.peers
  have := i.isLt
  have own : SlotModel.Schedule.owner f.cpu.external =
      SlotModel.Schedule.owner (traceWith e sig b j).cpu.external := by
    apply o.load
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine outer_rec (by omega) (by omega) ?_ (by omega)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have mode : memLoad f.cpu.external (SlotModel.Schedule.modeAddr i) 32 =
      memLoad (traceWith e sig b j).cpu.external (SlotModel.Schedule.modeAddr i) 32 := by
    have ma := SlotModel.Schedule.mode_nat i
    apply o.load
    refine ⟨by rw [ma]; omega,by rw [ma]; omega,?_⟩
    intro p lo hi
    rw [ma] at lo hi
    refine outer_rec (by omega) (by omega) ?_ (by omega)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  refine old.transfer (own.trans old.owned) (mode.trans old.mode)
    ⟨(controlKeep o i 728 (.inl rfl) (.inr rfl)).trans old.active.root,h.fs,
      old.active.fx.frame (fxKeep o i)⟩ ?_
  intro v ne
  exact ⟨heldKeep o v ne,fxKeep o v,fun off word => controlKeep o v off word (.inl ne)⟩

theorem AtAnswer.resources (h : AtAnswer w e sig b j i ip q f) (hb : Booted pin w e b)
    (src : LaterUser w e sig b j (traceWith e sig b j) i) (call : IssuedCall w e sig b j i n ip)
    (path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) q f) :
    UserResources w f := by
  have o := h.outer
  have old := src.resources
  exact old.keep (old.tables.of_present (tableKeep o) h.selected.ready.present)
    (archResources hb.1 old.io old.dma call path) (resourceKeep o)

end Kernel.Proofs.Direct.RunGuardCold.SysArch
