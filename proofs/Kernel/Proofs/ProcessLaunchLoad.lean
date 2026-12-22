import Kernel.Proofs.ProcessLaunchRows

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
open Kernel.Spec.Guarantees ProcessLaunch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {i : Fin 16} {s src info : Addr} {x y : View}
  {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role}

theorem finishBytes (h : Caller i s src info x)
    (done : RowsExit i s (started s src info x)
      (finalTable i x.ram (headerCount x.ram info) 0 x.ram) y)
    (bytes : PrefixBytes (r.bytes w) i y.ram (elfPhCount (r.bytes w))) :
    Cert 10 y (fun z => BootPost i s info x z ∧ LastBytes z.ram i (r.bytes w)) := by
  refine (leave h done.pc done.sp (h.returns done.delta.frame)).weaken fun z e => ?_
  have tables := h.localTables h.initial
  refine ⟨?_,?_⟩
  · refine ⟨e.pc,e.sp,e.ax,e.bx,e.bp,e.r12,e.r13,e.r14,e.r15,?_,?_,?_,?_,?_⟩ <;> rw [e.mem]
    · exact h.startFrame.trans done.delta.outside
    · exact done.delta.space
    · exact fun im => done.delta.image (im.frame tables)
    · exact done.delta.tables
    · exact fun va small old => done.delta.prior va small
        (old.frame small (tables.mono fun p hp => .inl (UserState.pages_area i p hp)))
  · rw [e.mem]
    exact fun n hn va hit last => (bytes n hn va hit last).2

theorem bootBytes (hw : valid w) (h : Caller i s src info x) (d : Source.Module w r src x.ram)
    (headers : Headers x.ram info (r.bytes w))
    (copy : ∀ l m, CopyBody w D r i s src l m) :
    HighCert.PublicTrack w D (journal i) (cost i x.ram info) x
      (fun z => BootPost i s info x z ∧ LastBytes z.ram i (r.bytes w)) := by
  unfold cost
  refine (HighCert.PublicTrack.ofDirect (enter h)).bind ?_
  rintro y ⟨head,mem⟩
  have pre := h.rowInput d
  have frame := h.startFrame
  rw [← mem] at pre frame
  obtain ⟨rows,count⟩ := h.headerRows
  rw [headers.count] at rows count ⊢
  refine (rowsBytes hw h pre head headers rows count frame rows.1 h.tree
    (fun k hk => False.elim (Nat.not_lt_zero k hk)) copy _ (Nat.zero_add _)).bind ?_
  rintro z ⟨done,bytes⟩
  rw [mem,← headers.count] at done
  exact .ofDirect (finishBytes h done bytes)

end Kernel.Proofs.Direct.ProcRecovery.Load
