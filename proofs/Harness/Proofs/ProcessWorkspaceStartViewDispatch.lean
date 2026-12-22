import Kernel.Proofs.ProcessFilesChmodSource
import Kernel.Proofs.ProcessPipeCallCommit
import Kernel.Proofs.ProcessSwitchFrame
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Proofs.Direct

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j t l k stop : Nat}

theorem dispatchEntry (boot : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (small : ProcessView.nr (traceWith e sig b) j < 34)
    (applied : ProcessView.Files.Applied (traceWith e sig b) j t) :
    ∃ m ip, j < m ∧ m ≤ t ∧
      ProcessFiles.Arrived w e sig b j i ip (ProcessView.nr (traceWith e sig b) j)
        m (traceWith e sig b m) ∧
      ProcessView.Unchanged i (traceWith e sig b j) (traceWith e sig b m) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have jt := applied.order
  obtain ⟨ent,n,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono jt) call
  have atJ := sim.state (cov.mono (Nat.le_of_lt jt))
  have plan := ProcessFiles.arrival ent issued (num := ProcessView.nr (traceWith e sig b) j)
    (congrArg (fun x : PlatformState => x.cpu.GPR[0].toNat) atJ.symm) small
  have pc := applied.pc
  rw [sim.state cov] at pc
  rcases plan (t+1) (Nat.le.step jt) with ⟨m,h,path,_,arr⟩ | ⟨h,path⟩
  · obtain ⟨_,actual,ticks⟩ := path.traced rfl issued.covered
    have mt : m ≤ t := Nat.le_of_not_gt fun lt => (ticks t jt lt).2.2 pc
    have jm : j < m := path.fold (fun d _ => j < d) (Nat.lt_succ_self _)
      (fun _ _ _ _ prev _ _ => Nat.lt_succ_of_lt prev)
    have tables := arr.pathTables (a := h) (.refl _)
    have bytes := arr.pathSlots ent issued (.zero m h)
    have tree := ent.src.user.cpu.ready.slot.focus.tree
    refine ⟨m,ip,jm,mt,?_,?_⟩
    · rw [sim.state (cov.mono mt),actual]
      exact arr
    rw [atJ,sim.state (cov.mono mt),actual]
    exact ⟨tables,fun _ _ _ => ProcessPipeCall.addressKeep tree tables,
      fun p hp _ => bytes p hp⟩
  exact (((path.traced rfl issued.covered).2.2 t jt (Nat.lt_succ_self t)).2.2 pc).elim

theorem fileFrameInterval (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (files : ProcessView.Files.History pin (traceWith e sig b) k stop)
    (lo : k ≤ j) (hi : l ≤ stop) (call : ProcessView.Call pin (traceWith e sig b) i j)
    (num : ProcessView.Files.Number (traceWith e sig b j) i)
    (next : ProcessView.Next (traceWith e sig b) i j l) :
    let s := traceWith e sig b
    let out := ProcessView.output (s j) i
    ∃ m t ip, j < m ∧ m ≤ t ∧ t < l ∧
      ProcessFiles.Arrived w e sig b j i ip (ProcessView.nr s j) m (s m) ∧
      ProcessView.Files.Applied s j t ∧ (s l).cpu.GPR[0] = (s t).cpu.GPR[0] ∧
      (ProcessView.Frame i (s j) (s l) out ↔
        Frame (c6iMetalLayout.slotTables i).contains (s m).cpu.external (s t).cpu.external ∧
        Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧ ¬ out p)
          (s m).cpu.external (s t).cpu.external) := by
  obtain ⟨t,tl,applied,ax,post⟩ := files.returned i j l lo hi call num next
  have small : ProcessView.nr (traceWith e sig b) j < 34 := by
    unfold ProcessView.nr
    rcases num with nums | ⟨nums,_⟩ <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at nums <;> omega
  obtain ⟨m,ip,jm,mt,arr,pre⟩ :=
    dispatchEntry boot (cov.mono (Nat.le_of_lt tl)) call small applied
  refine ⟨m,t,ip,jm,mt,tl,arr,applied,ax,?_,?_⟩
  · intro full
    exact ⟨fun p hp => (post.tables p hp).symm.trans
      ((full.tables p hp).trans (pre.tables p hp).symm),
      fun p hp => (post.bytes p hp.1 id).symm.trans
        ((full.bytes p hp.1 hp.2).trans (pre.bytes p hp.1 id).symm)⟩
  rintro ⟨pages,writes⟩
  have tree := (ProcessBoundary.ready boot (cov.mono (Nat.le_of_lt next.order))
    next.start).slot.image.slots i
  have tables : Frame (c6iMetalLayout.slotTables i).contains
      (traceWith e sig b j).cpu.external (traceWith e sig b t).cpu.external :=
    fun p hp => (pages p hp).trans (pre.tables p hp)
  refine ProcessSwitch.afterCopy ⟨tables,fun _ _ _ => ProcessPipeCall.addressKeep tree tables,?_⟩ post
  exact fun p hp miss => (writes p ⟨hp,miss⟩).trans (pre.bytes p hp id)

end Harness.Proofs.ProcessWorkspace.StartView
