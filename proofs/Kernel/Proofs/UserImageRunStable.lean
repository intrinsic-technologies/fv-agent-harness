import Kernel.Proofs.UserImageRunStableLoops
import Kernel.Proofs.UserImageRunSlot

namespace Kernel.Proofs.Direct.UserImage
open X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open HighCert (Track)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s d : Fin 16} {m : Ram}

theorem copy_leaves_stable (tree : UserState.Tree m s) (ne : s ≠ d) :
    ∃ n, ∀ x : View, Frame (SlotInit.pages s) m x.ram → CopyInput s d x →
      memLoad x.ram 0x123feb8 64 = 0x2057c4 →
      Track (fun _ => False) (journal d) n x (LeavesPost s d x) := by
  obtain ⟨n,scanAt⟩ := scan_stable tree d
  by_cases fit : Fits m s d
  · obtain ⟨a,ptes⟩ := small_loop_stable (i := 0) tree ne 16384 rfl
    obtain ⟨b,pdes⟩ := large_loop_stable (i := 0) tree ne fit 16384 rfl
    refine ⟨(((n+19)+a)+15)+b+10,fun x mem h ret => ?_⟩
    have ok : Fits x.ram s d := fit.frame mem
    have first : Cert (n+19) x (Begin s d x) :=
      (scanAt x mem h.toEntry).bind fun _ pre =>
        (setup_tables h.toEntry pre ok).bind (m := 3) fun _ tabs => tabs.beginLoop
    have smalls : Track (fun _ => False) (journal d) (n+19+a) x (SmallLoop s d x 16384) := by
      refine (Track.ofDirect first).bind fun y start =>
        ptes x y mem h.parent ⟨start.toSmallRegs,start.pc,?_⟩
      rw [start.mem]
      exact Progress.start s h.target h.child
    have transition := smalls.bind (k := 15) (R := LargeLoop s d x 0)
      (fun _ endPt => Track.ofDirect endPt.finish)
    have full := transition.bind (k := b) (R := LargeLoop s d x 16384)
      (fun y => pdes x y mem h.parent)
    exact full.bind fun _ last => Track.ofDirect
      ((last.finish ret).weaken fun _ q => .inl ⟨ok,q⟩)
  · refine ⟨n+9,fun x mem h ret => ?_⟩
    have fail : ¬Fits x.ram s d := fun ok => fit (ok.frame fun q hq => (mem q hq).symm)
    apply Track.ofDirect
    refine (scanAt x mem h.toEntry).bind fun _ q => ?_
    exact (error_return ret (q.reject fail) q.sp q.mem).weaken
      fun _ post => .inr ⟨fail,post⟩

theorem image_return_stable (m : Ram) (s d : Fin 16) :
    ∃ k, ∀ x : View, Caller s d x → Frame (SlotInit.pages s) m x.ram →
      tooMany x.ram s d = false → ∀ y z, Passing s d x y → LeavesPost s d y z →
        Cert k z (Post s d x) := by
  by_cases fits : Fits m s d
  · refine ⟨12,?_⟩
    rintro x h f ok y z p (⟨_,q⟩ | ⟨bad,_⟩)
    · exact p.success h ⟨ok,fits.frame f⟩ q
    · exact False.elim (bad (p.fits.mpr (fits.frame f)))
  · refine ⟨9,?_⟩
    rintro x h f _ y z p (⟨yes,_⟩ | ⟨bad,q,mem⟩)
    · exact False.elim (fits ((p.fits.mp yes).frame fun a ha => (f a ha).symm))
    · exact p.rejected h bad q mem

theorem copy_image_uniform (tree : UserState.Tree m s) (ne : s ≠ d) :
    ∃ n, ∀ x : View, Caller s d x → Frame (SlotInit.pages s) m x.ram →
      mapped x.ram s = mapped m s → Track (fun _ => False) (journal d) n x (Post s d x) := by
  cases guard : tooMany m s d with
  | true =>
    refine ⟨19+7,fun x h _ same => ?_⟩
    have bad : tooMany x.ram s d = true := by rw [tooMany,same]; exact guard
    exact Track.ofDirect ((count h).bind fun _ c => c.reject h bad)
  | false =>
    obtain ⟨n,call⟩ := copy_leaves_stable tree ne
    obtain ⟨k,finish⟩ := image_return_stable m s d
    refine ⟨19+(7+(n+k)),fun x h f same => ?_⟩
    have ok : tooMany x.ram s d = false := by rw [tooMany,same]; exact guard
    refine (Track.ofDirect (count h)).bind (k := 7+(n+k)) fun _ c => ?_
    refine (Track.ofDirect (c.invoke ok)).bind (k := n+k) fun y p => ?_
    have nestedFrame : Frame (SlotInit.pages s) m y.ram := by
      rw [p.mem]
      exact f.trans (nested_pages x s)
    have ret : memLoad y.ram 0x123feb8 64 = 0x2057c4 := by
      rw [p.mem]
      exact word64_at _ _ _
    exact (call y nestedFrame (p.input h) ret).bind fun z q =>
      Track.ofDirect (finish x h f ok y z p q)

end Kernel.Proofs.Direct.UserImage

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule UserImage.scan_loop_stable
slot_rule UserImage.preflight_stable
slot_rule UserImage.scan_stable
slot_rule UserImage.small_loop_stable
slot_rule UserImage.large_loop_stable
slot_rule UserImage.copy_leaves_stable
slot_rule UserImage.image_return_stable
slot_rule UserImage.copy_image_uniform

end Kernel.Proofs.Direct.SlotModel
