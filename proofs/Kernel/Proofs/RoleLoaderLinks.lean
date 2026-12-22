import Kernel.Proofs.RoleLoaderPipeExit
import Kernel.Proofs.FsRunCreate
import Kernel.Proofs.RegistryUnused

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def PipeKeep (a : Addr) :=
  ¬ DescriptorArea a ∧ ¬ FsRun.PipeArea a ∧ ¬ Window 0x123ff68 104 a

structure Links (k : Nat) (x y : View) : Prop where
  pc : y.pc = pipePc k
  sp : y.regs[4] = 0x123ffd0
  bp : y.regs[5] = x.regs[5]
  files : Registry.BootFiles k y.ram
  frame : Frame PipeKeep x.ram y.ram

variable {x y z t : View} {p : Fin 4} {a : Addr}

theorem tables_below (h : Registry.roleBytes a ∨ Registry.fileBytes a) :
    a.toNat < 0x222ae0 := by
  rcases h with h | h
  · have := Registry.role_below h
    omega
  · exact (Registry.file_bounds h).2

theorem CreateCall.files (c : CreateCall p x y) (old : Registry.BootFiles p.val x.ram) :
    Registry.BootFiles p.val y.ram := by
  refine old.frame (c.frame.mono ?_)
  intro a ha
  have := tables_below ha
  unfold Window
  omega

theorem CreateCall.saved (c : CreateCall p x y) (post : FsRun.Create.BootPost y p z) :
    SpillWords x (pipePc (p.val+1)) z.ram := by
  refine c.words.frame (post.frame.mono ?_)
  intro a ha
  unfold Window at ha
  unfold FsRun.PipeArea Window
  omega

theorem CreateCall.installed (c : CreateCall p x y) (old : Registry.BootFiles p.val x.ram)
    (post : FsRun.Create.BootPost y p z) :
    Registry.BootFiles (p.val+1) (installEnds z.ram p) := by
  have prior := c.files old
  have low : Frame (fun a => a.toNat < 0x211d60) y.ram z.ram := by
    apply post.frame.mono
    intro a ha
    unfold FsRun.PipeArea Window
    omega
  exact ⟨prior.toBootTables.install p low post.files,
    ((prior.unused.mono (Nat.le_succ p.val)).frame post.unused).install p⟩

theorem CreateCall.kept (c : CreateCall p x y) (post : FsRun.Create.BootPost y p z) :
    Frame PipeKeep x.ram (installEnds z.ram p) := by
  refine (c.frame.mono ?_).trans
    ((post.frame.mono ?_).trans ((installEnds_frame _ _).mono (fun _ hp => hp.1)))
  · intro a ha
    have h := ha.2.2
    unfold Window at h ⊢
    omega
  · intro a ha
    have h := ha.2.2
    refine ⟨ha.2.1,?_⟩
    unfold Window at h ⊢
    omega

theorem connect (p : Fin 4) (before : Links p.val x y) :
    Cert (19 + ((581 + 43*p.val) + 23)) y (Links (p.val+1) x) := by
  refine (create_entry p before.pc before.sp).bind fun z c => ?_
  have rows := (c.files before.files).pipes.files
  refine (FsRun.Create.pipe_create p rows c.pc c.sp c.readOut c.writeOut c.fetch).bind
    fun u post => ?_
  have r := c.toPipeRegs.kept (y := u) post.regs
  apply (pipe_exit post.pc post.sp post.ax r post.rd post.wr (c.saved post)).weaken
  intro t exit
  refine ⟨exit.1,exit.2.1,exit.2.2.1.trans before.bp,?_,?_⟩
  · rw [exit.2.2.2]
    exact c.installed before.files post
  · rw [exit.2.2.2]
    exact before.frame.trans (c.kept post)

theorem boot_pipes (pc : x.pc = 0x2080c3) (sp : x.regs[4] = 0x123ffd0)
    (files : Registry.BootFiles 0 x.ram) : Cert 2750 x (Links 4 x) := by
  have start : Links 0 x x := ⟨pc,sp,rfl,files,Frame.refl _⟩
  refine (connect 0 start).bind (m := 2127) fun _ first => ?_
  refine (connect 1 first).bind (m := 1461) fun _ second => ?_
  refine (connect 2 second).bind (m := 752) fun _ third => ?_
  exact connect 3 third

end Kernel.Proofs.Direct.RoleLoader
