import Harness.Proofs.Transfer.Delta

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {p : Pipe} {a v : Word} {b : Bytes}
variable [DataModel σ] [StackModel σ]

def back (p : Pipe) : Nat := if p.writes then 1 else 0

theorem joinReturn (h : Here s (sysOff p + 2)) :
    ∃ t, Segment s t (back p) 0x24 [] := by
  unfold back
  unfold sysOff at h
  cases dir : p.writes <;> rw [dir] at h
  · exact ⟨s,.nil s,h,rfl,fun _ _ => rfl⟩
  · obtain ⟨t,e⟩ := afterWrite h
    exact ⟨t,e.seg⟩

structure Resumes (p : Pipe) (s t : X86.State σ) (v : Word) : Prop where
  here : Here t (sysOff p + 2)
  ret : gpr t 0 = v
  preserve : Keep s t [0,1,11]

theorem resume (trap : Trap p s a b) (h : Resumes p s t v) :
    ∃ u, Segment t u (13+back p) (if valid v b then 0x4d else 0x71) Scratch ∧
      Regs p u (bump a (delta v b)) (b.drop (delta v b)).length := by
  obtain ⟨w,ew⟩ := joinReturn h.here
  have frame : Keep s w [0,1,11] := fun j hj => (ew.frame j (by simp)).trans (h.preserve j hj)
  have ret := (ew.frame 0 (by decide)).trans h.ret
  have size := (frame 2 (by decide)).trans trap.amount
  have regs := trap.regs.keep (t := w) (fun j hj => frame j
    (fun hmem => hj ((show [0,1,11] ⊆ ([0,1,2,11] : List Reg) by decide) hmem)))
  obtain ⟨x,ex,err,zf⟩ := checkReturn ew.dest ret size
  obtain ⟨y,ey,ry⟩ := adjust ex.dest (regs.keep (ex.frame_as (by decide)).frame)
    trap.size ((ex.frame 0 (by decide)).trans ret) zf
  obtain ⟨z,ez,flag⟩ := testError ey.dest
  obtain ⟨u,eu⟩ := branchOnError ez.atNext
  have rb : octet y 2 = octet x 2 := congrArg (BitVec.setWidth 8) (ey.frame 2 (by decide))
  have e : (if cond z 4 then 0x71 else 0x4d : Nat) =
      if valid v b then 0x4d else 0x71 := by
    rw [flag,rb,err]
    cases valid v b <;> rfl
  rw [e] at eu
  have last := ez.seg.append eu.seg
  exact ⟨u,(ew.append (ex.append (ey.append last))).frame_as (by decide),
    ry.keep (last.frame_as (by decide)).frame⟩

end JobChannel.CoreTransfer
