import Kernel.Proofs.RoleLoaderJournalContext
import Kernel.Proofs.UserCopyRunBootStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {r : Role} {a x t y z : View}

theorem return_role_kept (h : VectorPlaced w r x t)
    (f : Frame (FinishKeep r.slot) t.ram z.ram) (pres : Present z.ram)
    (out : BootTail r.slot (memLoad t.ram 0x123ff50 64) 0x103feffc0 a y z) :
    Guard 13 z (fun u => RoleInstalled w r x u ∧ Frame (FinishKeep r.slot) t.ram u.ram) := by
  have saved := f.mono fun _ => FinishKeep.caller r.slot
  have ret := saved.load (a := 0x123ff98) (n := 64) (by simp [Inside,Window]; intros; omega)
  have words := h.state.saved.words.frame
    (saved.mono (fun _ hp => by unfold Window at hp ⊢; omega))
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.complete_role (r := r)
    out.returned.pc out.returned.sp (ret.trans h.state.saved.ret)
    out.returned.success words).weaken
  intro u rest
  exact ⟨h.installed f pres out rest,by rw [rest.mem]; exact f⟩

theorem finish_role_kept (h : VectorPlaced w r x t) :
    Guard finishCost t (fun u => RoleInstalled w r x u ∧ Frame (FinishKeep r.slot) t.ram u.ram) := by
  refine (prepare_return h).bind (m := 20) ?_
  rintro v ⟨pres,f,a,y,pop,tail⟩
  refine (LoaderBoundary.Direction.Checked.UserCopy.Boot.restoreAt
    (ret := 0x2016c0) Registry.PC.Checked.RoleLoader.commit_pops pop.pc pop.stack
    boot_stack.saved (by decide) pop.saved).bind (m := 13) fun z out => ?_
  exact return_role_kept h (by rw [out.mem]; exact f) (by rw [out.mem]; exact pres)
    (pop.returned (a := y) out tail)

end Kernel.Proofs.Direct.RoleLoader.Journal
