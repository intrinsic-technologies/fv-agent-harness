import Kernel.Proofs.RoleLoaderJournalDirection

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {r : Role} {a x y u v : View}

theorem run_to_pid (call : InitCall w r a x) :
    Guard 3678 x (fun u => u.pc = 0x200e28 ∧
      ∃ y, Cleared r x y ∧ u.regs = y.regs ∧ u.ram = runnable r y.ram) := by
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.clear_record call).bind
    (m := 1) fun y cl => ?_
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.put_runnable cl.pc cl.regs).weaken
  exact fun _ h => ⟨h.1,y,cl,h.2⟩

theorem write_identity (reg : InitRegs r y) (eq : u.regs = y.regs)
    (mem : u.ram = runnable r y.ram) (pid : LoaderBoundary.Allocated 0x200e37 u v) :
    Guard 3 v (fun z => z.pc = 0x200e4c ∧ KeepsRegs [0,1] y.regs z.regs ∧
      z.ram = allocated r y.ram) := by
  have stable : KeepsRegs [0,1] y.regs v.regs := by
    rw [← eq]
    intro j hj exclude
    simp at exclude
    exact pid.rest j hj exclude.1 exclude.2
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.put_id
    pid.pc (reg.kept (y := v) stable)).weaken
  rintro z ⟨ip,regs,words⟩
  refine ⟨ip,by rw [regs]; exact stable,?_⟩
  rw [words,pid.ax,pid.ram,mem]
  simp [allocated]

theorem publish_after_pid (cl : Cleared r x y) (eq : u.regs = y.regs)
    (mem : u.ram = runnable r y.ram) (pid : LoaderBoundary.Allocated 0x200e37 u v) :
    Guard 7 v (Publication r y) := by
  refine (write_identity cl.regs eq mem pid).bind (m := 4) fun z alloc => ?_
  have f : Frame (Window 0x123ff60 8) y.ram z.ram := by
    rw [alloc.2.2]; exact allocated_frame _ _
  have fs : memLoad z.ram 0x123ff64#64 32 = r.fs.setWidth 32 := by
    refine (f.load ?_).trans cl.fs
    simp [Inside,Window]; intros; omega
  have fork : memLoad z.ram 0x123ff60#64 32 = r.fs.setWidth 32 := by
    refine (f.load ?_).trans cl.fork
    simp [Inside,Window]; intros; omega
  have regs := cl.regs.kept (y := z) alloc.2.1
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.put_permissions
    alloc.1 regs fs fork).weaken
  rintro t ⟨ip,rest,writes⟩
  refine ⟨ip,?_,regs.kept rest,?_⟩
  · exact (rest 4 (by decide) (by decide)).trans
      ((alloc.2.1 4 (by decide) (by decide)).trans cl.sp)
  · rw [writes,alloc.2.2]
    rfl

variable [Kernel.Proofs.NetworkConfig]

theorem run_after_pid (call : InitCall w r a x) (layout : UserMap.LayoutWords x.ram)
    (code : Immutable x.ram) (loading : Registry.Loading r.slot.val x.ram)
    (cl : Cleared r x y) (eq : u.regs = y.regs)
    (mem : u.ram = runnable r y.ram) (pid : LoaderBoundary.Allocated 0x200e37 u v) :
    Guard 2598 v (Initialized w r x) :=
  (publish_after_pid cl eq mem pid).bind (m := 2591) fun _ post =>
    LoaderBoundary.Direction.Checked.RoleLoader.Journal.init_finish call cl post layout code loading

end Kernel.Proofs.Direct.RoleLoader.Journal
