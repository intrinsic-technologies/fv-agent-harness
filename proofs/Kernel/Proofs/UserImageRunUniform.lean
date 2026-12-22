import Kernel.Proofs.UserImageRunCopyLeaves

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {s d : Fin 16} {m r : Ram}

theorem scan_uniform (after : UserState.Tree r s) (d : Fin 16) :
    ∃ n, ∀ x : View, stored x = r → Entry s d x → Cert n x (Scanned s d x) := by
  obtain ⟨n,run⟩ := preflight after d
  refine ⟨33+n,fun x eq h => (enter h).bind ?_⟩
  rintro y ⟨pc,idx,t⟩
  refine (run y (t.mem.trans eq) pc idx t.ptr t.src).weaken fun z q => ?_
  have result := q.result
  rw [t.mem] at result
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,t.keep.trans (q.regs.mono ?_),q.mem.trans t.mem⟩,result⟩
  · exact (q.regs 0 (by decide) (by decide)).trans t.index
  · exact (q.regs 4 (by decide) (by decide)).trans t.sp
  · exact (q.regs 5 (by decide) (by decide)).trans t.bp
  · exact (q.regs 6 (by decide) (by decide)).trans t.ptr
  · exact (q.regs 7 (by decide) (by decide)).trans t.high
  · exact (q.regs 12 (by decide) (by decide)).trans t.root
  · exact (q.regs 14 (by decide) (by decide)).trans t.src
  · simp

theorem copy_leaves_uniform (tree : UserState.Tree m s) (after : UserState.Tree r s)
    (ne : s ≠ d) (parent : SlotBacked m s)
    (ret : memLoad m 0x123feb8 64 = 0x2057c4) :
    ∃ n, ∀ x : View, x.ram = m → stored x = r → CopyInput s d x →
      Track (fun _ => False) (journal d) n x (LeavesPost s d x) := by
  obtain ⟨n,scanAt⟩ := scan_uniform after d
  by_cases fit : Fits m s d
  · obtain ⟨a,ptes⟩ := small_loop (i := 0) tree ne parent 16384 rfl
    obtain ⟨b,pdes⟩ := large_loop (i := 0) tree ne parent fit 16384 rfl
    refine ⟨(((n+19)+a)+15)+b+10,fun x mem save h => ?_⟩
    have ok : Fits x.ram s d := mem.symm ▸ fit
    have first : Cert (n+19) x (Begin s d x) :=
      (scanAt x save h.toEntry).bind fun _ pre =>
        (setup_tables h.toEntry pre ok).bind (m := 3) fun _ tabs => tabs.beginLoop
    have smalls : Track (fun _ => False) (journal d) (n+19+a) x (SmallLoop s d x 16384) := by
      refine (Track.ofDirect first).bind fun y start =>
        ptes x y mem ⟨start.toSmallRegs,start.pc,?_⟩
      rw [start.mem]
      exact Progress.start s h.target h.child
    have transition := smalls.bind (k := 15) (R := LargeLoop s d x 0)
      (fun _ endPt => Track.ofDirect endPt.finish)
    have full := transition.bind (k := b) (R := LargeLoop s d x 16384)
      (fun y => pdes x y mem)
    exact full.bind fun _ last => Track.ofDirect
      ((last.finish (mem.symm ▸ ret)).weaken fun _ q => .inl ⟨ok,q⟩)
  · refine ⟨n+9,fun x mem save h => ?_⟩
    have fail : ¬Fits x.ram s d := mem.symm ▸ fit
    apply Track.ofDirect
    refine (scanAt x save h.toEntry).bind fun _ q => ?_
    exact (error_return (mem.symm ▸ ret) (q.reject fail) q.sp q.mem).weaken
      fun _ post => .inr ⟨fail,post⟩

end Kernel.Proofs.Direct.UserImage
