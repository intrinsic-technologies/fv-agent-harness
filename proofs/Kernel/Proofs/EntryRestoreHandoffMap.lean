import Kernel.Proofs.EntryRestoreHandoffTiming
import Kernel.Proofs.EntryRestoreRepPlan
import Kernel.Proofs.BootContinuationPrefix
import Kernel.Proofs.MacLogJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Rep

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i j k n : Nat} {m : Ram} {Q : View → Prop}

namespace Handoff

structure Mapped (b : PlatformState) : Prop where
  es : b.cpu.ES.is_code.isSome ∧ b.cpu.ES.is_64bit_mode_data_segment.isSome
  df : DirectionFlagClear b.cpu.RFLAGS
  root : b.cpu.CR3 = 0x1a00000
  pt : BootPT.Ready b.cpu.external
  page : Wipe.page.backed b.cpu.external
  boot : Wipe.boot.backed b.cpu.external

def Outside (w : InitialWorld) (p : Addr) : Prop :=
  ¬ Window 0x123ffc8 8 p ∧ Resume.StableByte w p

omit [Kernel.Proofs.NetworkConfig] in
theorem outside {p : Addr} {task : Wipe} (hw : valid w) (hp : task.area p) : Outside w p := by
  refine ⟨?_,Wipe.stable hp hw⟩
  have := Wipe.bounds hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Mapped.transfer (h : Mapped b) (hw : valid w)
    (es : c.cpu.ES = b.cpu.ES) (root : c.cpu.CR3 = b.cpu.CR3)
    (ctrl : clearStatusFlags c.cpu.RFLAGS = clearStatusFlags b.cpu.RFLAGS)
    (fr : Frame (Outside w) b.cpu.external c.cpu.external) : Mapped c := by
  have backed {task : Wipe} (present : task.backed b.cpu.external) :
      task.backed c.cpu.external := by
    intro p hp
    rw [fr _ (outside hw hp)]
    exact present _ hp
  refine ⟨es.symm ▸ h.es,?_,root.trans h.root,h.pt.frame (fr.mono ?_),
    backed h.page,backed h.boot⟩
  · unfold DirectionFlagClear
    rw [← dfBit_clearStatusFlags,ctrl,dfBit_clearStatusFlags]
    exact h.df
  · intro p hp
    refine ⟨?_,Inputs.stable hw (Direct.Inputs.tables hp)⟩
    unfold BootPT.area at hp
    unfold Window
    omega

theorem Mapped.pageExit (h : Mapped b) (post : Wipe.Exit w e .page b c) : Mapped c :=
  ⟨post.es.symm ▸ h.es,post.flags.symm ▸ h.df,post.root,post.pt,post.backed,
    post.otherBacked (by intro h; cases h) h.boot⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Mapped.cursor (h : Mapped b) (task : Wipe)
    (ip : b.cpu.RIP = task.pc) (di : b.cpu.GPR[7] = task.linear)
    (ax : b.cpu.GPR[0] = 0) (cx : b.cpu.GPR[1] = bump task.count) :
    Wipe.Cursor task 0 b := by
  refine ⟨by cases task <;> decide,ip,?_,ax,cx,h.es,h.df,h.root,h.pt,?_⟩
  · simpa [regRdi,Wipe.addr] using di
  · cases task
    · exact h.page
    · exact h.boot

theorem Timed.mapped (h : Timed w e sig n i b Q j c) (pre : Mapped b)
    (ctrl : clearStatusFlags c.cpu.RFLAGS = clearStatusFlags b.cpu.RFLAGS)
    (fr : Frame (Outside w) b.cpu.external c.cpu.external) : Mapped c :=
  pre.transfer h.ready.cpu.world h.es h.cr3 ctrl fr

end Handoff

end Kernel.Proofs.Direct.EntryRestore
