import Kernel.Proofs.SysCallAdminCmd
import Kernel.Proofs.SysCallAdminPollStart

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NicAdmin.Submit (Start Tail patch_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {h : Nat} {q : Addr} {m n : Ram}

theorem inputs_not_aq (hin : Inputs q) (aq : AqByte h q) : False := by
  have hd : 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 := by
    have := aqSlot_nat h
    have := Nat.mod_lt h (show 32 > 0 by decide)
    unfold AqByte Window at aq
    omega
  rcases Direct.HighCert.Support.inputs (fun _ => False) hin with ⟨_,no⟩ | ⟨lo,_⟩
  · exact no hd
  · omega

abbrev BellKeep (p : Addr) : Prop := Inputs p ∧ ¬ PollArea p ∧ ¬ Window 0x62a9e0 2 p

theorem rawFrame {b0 c1 c2 c3 : PlatformState} {y1 y2 y3 : View} {op flag : BitVec 8}
    (hh : h < 13) (st : Start 0x123fe48 0x123fe90 h (view b0) y1) (my1 : Matches y1 (view c1))
    (post : AqPosted h op flag (view c1) y2) (my2 : HighCert.Matches DmaRun.InputByte y2 (view c2))
    (tl : Tail h (view c2) y3) (my3 : Matches y3 (view c3)) :
    Frame BellKeep (view b0).ram c3.cpu.external := by
  have s1 : Frame BellKeep (view b0).ram y1.ram := by
    rw [st.ram]
    refine ((spillFrame (view b0)).mono fun p hp w => hp.2.1 (by
      unfold PollArea Window at *; omega)).trans ?_
    have lit : (0x123fe90 : Addr).toNat = 0x123fe90 := rfl
    exact (patch_frame cmdWs h _).mono fun p hp => ⟨fun w => hp.2.1 (by
      unfold PollArea Window at *; rw [lit] at w; omega),fun eq => hp.2.1 (by
      rw [eq]; unfold PollArea Window; decide)⟩
  have s2 : Frame BellKeep y1.ram y2.ram :=
    (my1.mem.mono fun _ hp => hp.1).trans ((post.frame hh).mono fun _ hp aq => inputs_not_aq hp.1 aq)
  have s3 : Frame BellKeep y2.ram y3.ram := by
    refine (my2.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.1).trans ?_
    rw [tl.ram]
    exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun p hp lo hi => hp.2.2 ⟨by simpa using lo,
      by simpa using hi⟩
  exact s1.trans (s2.trans (s3.trans (my3.mem.mono fun _ hp => hp.1)))

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
