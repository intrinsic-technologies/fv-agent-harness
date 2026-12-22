import Kernel.Proofs.FamilyExecCommitUnmap
import Kernel.Proofs.FamilyVmAnswer

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (entryAddr)
open Direct.UserMap (ReloadEvent)
open Direct.FsRun (RuntimeTables)
open SlotModel.SysTransition (GuardBytes)
open Assembly.Slice (ResourceBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x u : View} {p : Addr} {m r : Ram} {i : Fin 16} {w : InitialWorld}
  {e : PlatformEnv} {sig : SignalSchedule} {a b c d : PlatformState} {k j l n t : Nat}

def ExecHeader (p : Addr) : Prop :=
  Window 0x20d000 0x210 p ∨ (∃ v : Fin 16, Window (0x20d210 + 912*v.val) 760 p) ∨
    RunService.DriverWord p

theorem ExecHeader.caller (hp : ExecHeader p) : ExecCallerBytes p := by
  rcases hp with g | ⟨v,h⟩ | drv
  · exact .inl g
  · exact .inr (.inl ⟨v,by unfold Window at h ⊢; omega⟩)
  · exact .inr (.inr (.inl drv))

theorem ExecHeader.input (hp : ExecHeader p) : Inputs p := ExecCallerBytes.input hp.caller

theorem ExecHeader.guard (hp : GuardBytes p) : ExecHeader p := by
  rcases hp with cur | ⟨v,role⟩
  · exact .inl (by unfold Window at cur ⊢; omega)
  · exact .inr (.inl ⟨v,by unfold Window at role ⊢; omega⟩)

theorem ExecHeader.resource (hp : ResourceBytes p) : ExecHeader p := by
  rcases hp with g | ⟨v,h⟩
  · exact .inl (by unfold Window at g ⊢; omega)
  · exact .inr (.inl ⟨v,by unfold Direct.UserAlloc.brkArea Window at h; unfold Window; omega⟩)

theorem ExecSurvivors.ofHeader (fr : Frame ExecHeader m r) : ExecSurvivors i m r := by
  intro v _
  apply fr.mono
  intro q h
  have win := h.bounds
  exact .inr (.inl ⟨v,by unfold Window at win ⊢; omega⟩)

theorem ExecHeader.low (hp : ExecHeader p) : p.toNat < 0x62a9ec := by
  rcases hp with g | ⟨v,h⟩ | drv
  · unfold Window at g; omega
  · unfold Window at h; omega
  · exact drv.range.2

theorem ExecHeader.count (hp : ExecHeader p) (i : Fin 16) :
    ¬ Window (Direct.UserMap.countAddr i).toNat 8 p := by
  rw [Direct.UserMap.count_nat]
  unfold Window
  rcases hp with g | ⟨v,h⟩ | drv
  · unfold Window at g; omega
  · unfold Window at h; omega
  · have := drv.range; omega

theorem ExecHeader.unmap (hp : ExecHeader p) (i : Fin 16) :
    Direct.RoleLoader.OutsideUnmap i 0x123fe40 p := by
  have := hp.low
  have := (SlotInit.bounds i 3 (by decide)).1
  refine ⟨?_,?_,hp.count i⟩
  · unfold Window; simp only [BitVec.reduceToNat]; omega
  · unfold Direct.UserMap.leaves Window; omega

theorem ExecHeader.load (hp : ExecHeader p) (i : Fin 16) :
    Direct.ProcRecovery.Load.outside i 0x123fe40 p := by
  have := hp.low
  have := (BootPT.slot_bounds i).1
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  refine ⟨?_,?_,hp.count i,?_⟩
  · unfold Window; simp only [BitVec.reduceToNat]; omega
  · unfold Direct.ProcRecovery.Load.entries Window; omega
  · unfold Direct.ProcRecovery.Load.data Window; omega

variable [Kernel.Proofs.NetworkConfig]

theorem ExecUnmapped.header (h : ExecUnmapped w e sig b i l c t d) :
    Frame ExecHeader c.cpu.external d.cpu.external := by
  obtain ⟨u,load,mt⟩ := h.caller
  exact (load.frame.mono fun _ hp => ExecHeader.unmap hp i).trans
    (mt.mem.mono fun _ hp => ExecHeader.input hp)

theorem ExecUnmapped.tables (h : ExecUnmapped w e sig b i l c t d)
    (rt : RuntimeTables w c.cpu.external) : RuntimeTables w d.cpu.external := by
  obtain ⟨u,load,mt⟩ := h.caller
  exact rt.of_present ((execUnmapTable load).trans
    (mt.mem.mono fun _ hp => hp.records.input)) h.ready.present

theorem ExecUnmapped.installed (h : ExecUnmapped w e sig b i l c t d) :
    SlotInit.Installed i d.cpu.external := by
  obtain ⟨u,load,mt⟩ := h.caller
  exact load.installed.frame (mt.mem.mono fun q hp =>
    Direct.Inputs.tables (Direct.UserState.pages_area i q hp))

theorem ExecUnmapped.pageFrame (h : ExecUnmapped w e sig b i l c t d) :
    Frame (fun q => BootPT.area q ∧ ¬ Direct.UserMap.leaves i q)
      c.cpu.external d.cpu.external := by
  obtain ⟨u,load,mt⟩ := h.caller
  refine (load.frame.mono ?_).trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp.1)
  intro q hp
  have area := hp.1
  have cnt := Direct.UserMap.count_nat i
  unfold BootPT.area at area
  refine ⟨?_,hp.2,?_⟩
  · unfold Window; simp only [BitVec.reduceToNat]; omega
  · unfold Window; omega

theorem ExecUnmapped.image (h : ExecUnmapped w e sig b i l c t d)
    (im : Direct.UserState.Image c.cpu.external) : Direct.UserState.Image d.cpu.external := by
  have common : Frame SlotModel.Protected c.cpu.external d.cpu.external :=
    h.pageFrame.mono fun _ hp => ⟨hp.1,fun hit => hp.2 ⟨i,Registry.leaf_bounds hit⟩⟩
  refine ⟨im.boot.keep (common.mono fun _ => SlotModel.Protected.boot),
    BootPT.slots_keep im.devices (common.mono fun _ => SlotModel.Protected.devices),
    ?_,h.ready.tables.installed⟩
  intro v
  by_cases eq : v = i
  · subst v
    exact .of_installed h.installed
  · exact (im.slots v).frame (h.pageFrame.mono fun q hp =>
      ⟨Direct.UserState.pages_area v q hp,Registry.leaf_other eq hp⟩)

theorem ExecUnmapped.selected (h : ExecUnmapped w e sig b i l c t d)
    (sel : Selected w e i c) : Selected w e i d := by
  have path := h.path.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ s => s.step.1
  exact ⟨h.ready,h.kernel,sel.system.transfer h.kept.regs,h.image sel.image,
    h.kept.root.trans sel.root,ReloadEvent.memory path sel.ready h.ready h.kept sel.memory,
    by rw [h.data.debugctl]; exact sel.off⟩

structure ExecLoadFrame (i : Fin 16) (x u : View) : Prop where
  start : ImageCommitStart i x
  bp : u.regs[5] = 0x123fe90
  bx : u.regs[3] = entryAddr i
  r14 : u.regs[14] = 0x123fea8
  r15 : u.regs[15] = 0x123fec0
  words : Direct.UserCopy.Words 0x123fe68 0x201c36 x u.ram

theorem ExecUnmapped.loadFrame (h : ExecUnmapped w e sig b i l c t d)
    (start : ImageCommitStart i (view c)) : ExecLoadFrame i (view c) (view d) := by
  obtain ⟨u,load,mt⟩ := h.caller
  refine ⟨start,?_,?_,?_,?_,load.words.frame Direct.RoleLoader.exec_stack.saved ?_⟩
  · rw [mt.regs]; exact load.bp
  · rw [mt.regs]; exact load.bx
  · rw [mt.regs]; exact load.r14.trans start.info
  · rw [mt.regs]; exact load.r15.trans start.src
  apply mt.mem.mono
  intro q hp
  apply SlotModel.Workspace.input
  right; left
  change Window 0x123fe68 56 q at hp
  unfold Window at hp
  omega

theorem ExecUnmapped.payload (h : ExecUnmapped w e sig b i l c t d)
    (v : ExecImageVisit w e sig b k i j a n l c) :
    (∃ rs m, ExecSaved rs m d.cpu.external) ∧ ExecLoadData d.cpu.external n := by
  obtain ⟨_,load,mt⟩ := h.caller
  obtain ⟨rs,m,saved⟩ := v.saved
  exact ⟨⟨rs,m,saved.keep ((execUnmapFrame load).trans
    (mt.mem.mono fun _ hp => ExecCommitBytes.input hp))⟩,
    (v.src.unmap load).actual mt⟩

theorem ExecUnmapped.actualCaller (h : ExecUnmapped w e sig b i l c t d)
    (start : ImageCommitStart i (view c)) (src : ExecLoadData d.cpu.external n)
    (io : DwordCompare.Write.Resources d.cpu.external) :
    Direct.ProcRecovery.Load.Caller i 0x123fe40 0x123fec0 0x123fea8 (view d) := by
  obtain ⟨_,load,mt⟩ := h.caller
  refine ⟨mt.pc.trans load.pc,?_,(mt.mem.load (by direct_bounds)).trans load.fetch,?_,?_,?_,
    by decide,by decide,by decide,by decide,src.valid,io.data,
    .of_installed h.installed,io.slots i,h.ready.present⟩
  · rw [mt.regs]; exact load.rsp
  · rw [mt.regs]; exact load.procArg
  · rw [mt.regs]; exact load.source.trans start.src
  · rw [mt.regs]; exact load.info.trans start.info

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
