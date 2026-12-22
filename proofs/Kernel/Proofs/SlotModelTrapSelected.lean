import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.SlotModelTrapState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n : Nat}
variable {b c : PlatformState} {i : Fin 16} {o : StepObs} {x y : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Cert.matching (h : Cert n x Q) (mt : Matches x y) :
    Cert n y (fun v => ∃ u, Q u ∧ Matches u v) := by
  induction h generalizing y with
  | done out => exact .done ⟨_,out,mt⟩
  | @issue n x _ pc op site atPC g cont ih =>
    obtain ⟨guard,equal⟩ := site.stable mt g
    refine .issue site (mt.pc.trans atPC) guard fun q => ?_
    rw [equal]
    exact ih q (mt.apply _)

namespace Trap

theorem Checked.outside (h : Checked w e sig k b c o) :
    Frame (fun p => Resume.StableByte w p ∧ ¬ Workspace p) b.cpu.external c.cpu.external := by
  rcases h with pause | ⟨_,ret⟩
  · exact pause.stable.mono fun _ hp => hp.1
  obtain ⟨_,issue,svc⟩ := ret.bus
  have cpu := issue.frame
  rw [(raised_fields (sig k) b).2.2.2.2.1] at cpu
  exact (cpu.mono fun _ hp => hp.2).trans (svc.frame.mono fun _ hp => hp.1.2)

theorem Checked.slot (h : Checked w e sig k b c o) (hw : valid w) (u : Fin 16) :
    Frame (c6iMetalLayout.slotRange u).contains b.cpu.external c.cpu.external := by
  apply h.outside.mono
  intro p hp
  have out := NanoTime.slot_outside hw u p hp
  refine ⟨out.1,?_⟩
  rintro (reg | ist)
  · exact out.2 reg
  have low := Nat.le_trans (c6iMetalLayout_slotBounds u).1 hp.1
  unfold Ist at ist
  omega

theorem Checked.memory (path : Span e sig (Checked w e sig) k b j c)
    (hb : Ready w e b) (hc : Ready w e c) (keep : Kept b c)
    (old : UserRun.UserMemory b.cpu.external) (back : UserRun.TrapBacked c.cpu.external) :
    UserRun.UserMemory c.cpu.external := by
  refine ⟨old.holes.slot keep.tables,old.installed.frame (Checked.tables path).fields,
    back,hc.backed,fun u => ?_⟩
  exact path.fold (fun _ a => UserRun.SlotBacked a.cpu.external u) (old.slots u)
    fun _ _ _ _ prev _ step => prev.frame (step.slot hb.world u)

structure Selected (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (b : PlatformState) : Prop where
  ready : Ready w e b
  seg : Segments b
  system : UserState.System b.cpu
  image : UserState.Image b.cpu.external
  root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i
  memory : UserRun.UserMemory b.cpu.external
  off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0

theorem Selected.ofSlot (h : SlotModel.Selected w e i b) : Selected w e i b :=
  ⟨h.ready,.inl h.kernel.segments,h.system,h.image,h.root,h.memory,h.off⟩

theorem Selected.toSlot (h : Selected w e i b) (kernel : KernelState b) :
    SlotModel.Selected w e i b :=
  ⟨h.ready,kernel,h.system,h.image,h.root,h.memory,h.off⟩

theorem Selected.follow (h : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (proof : Cert n x Q) (mt : Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (Checked w e sig) n k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ Caches b c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := followWith (i := k) (sig := sig) (handler he) h.ready h.memory.trap h.seg proof mt
  apply plan.history.weaken
  rintro j c ⟨path,_,hc,back,sc,keep,data,cache,y,q,mc⟩
  have pt : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    have input : Direct.Inputs p := Direct.Inputs.tables hp
    exact (mc.ordinary.mem p input).trans (((tables y q) p hp).trans (mt.ordinary.mem p input).symm)
  exact ⟨⟨hc,sc,h.system.transfer keep.regs,hc.image h.image pt,keep.root.trans h.root,
    Checked.memory path h.ready hc keep h.memory back,by rw [data.debugctl]; exact h.off⟩,
    keep,data,cache,y,q,mc⟩

theorem Selected.followSlot (h : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (proof : SlotModel.Cert n x Q) (mt : Direct.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (Checked w e sig) n k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ Caches b c ∧
      ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  refine (h.follow (sig := sig) (k := k) he (.ofSlot (proof.matching mt)) (.refl _) ?_).weaken ?_
  · rintro z ⟨y,q,my⟩ p hp
    have input : Direct.Inputs p := Direct.Inputs.tables hp
    exact (my.mem p input).trans (((tables y q) p hp).trans (mt.mem p input).symm)
  · rintro _ _ ⟨sel,keep,data,cache,z,⟨y,q,my⟩,mz⟩
    exact ⟨sel,keep,data,cache,y,q,my.trans mz.ordinary⟩

end Trap
end Kernel.Proofs.Direct.SlotModel
