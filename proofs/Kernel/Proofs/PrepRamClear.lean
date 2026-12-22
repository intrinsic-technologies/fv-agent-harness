import Kernel.Proofs.PrepRamGuards
import Kernel.Proofs.PrepRamMultiboot
import Kernel.Proofs.PrepJoinFixed
import Kernel.Proofs.EntryRestoreRepPrep

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure StackPost (m : Ram) (key : Addr) (y : View) : Prop where
  ip : y.pc = 0x20036e
  sp : y.regs[4] = 0x1240000
  dx : y.regs[2] = key
  di : y.regs[7] = 0x1220000
  cx : y.regs[1] = 0x4000
  ax : y.regs[0] = 0
  ram : y.ram = memStore m 0x20d20c (0x800000#32)

structure AtClear (m : Ram) (key : Addr) (s : GrubBoot.State) : Prop where
  cursor : EntryRestore.Rep.Prep.Cursor .stack 0 s
  sp : s.cpu.GPR[4] = 0x1240000
  dx : s.cpu.GPR[2] = key
  frame : Frame (fun p => ¬ PrepCert.Scratch p) (memStore m 0x20d20c (0x800000#32)) s.cpu.external

variable {m : Ram} {key : Addr} {s : GrubBoot.State} {y : View} {l : Loader}
  {w : InitialWorld} {e : PlatformEnv}

theorem info_store (bank : Backed m ⟨0x100000,0x3ff00000⟩) :
    PrepCert.Store m 0x20d20c 4 := by
  have back : Backed m ⟨0x20d20c,4⟩ := low_backed bank (by decide) (by decide)
  refine ⟨⟨by decide,⟨by decide,.inr (by decide)⟩,fun _ hi =>
    back _ (LoaderSpan.member (by decide) hi),by decide,?_⟩,by decide,?_⟩
  · intro p hp
    exact .inr (Nat.le_trans (by decide : (0x20d20c#64).toNat + 4 ≤ 0x1208fd8) hp.1)
  · intro p hp
    simp only [BitVec.reduceToNat]
    rcases hp with code | pt | desc
    · unfold imm inText inRO at code
      omega
    · have ha := BootPT.used.area pt
      unfold BootPT.area at ha
      omega
    · omega

theorem info_permit : PrepCert.Permit w l (.store 0x20d20c (0x800000#32)) := by
  intro p lo hi
  left
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  simp only [BitVec.reduceToNat] at lo hi
  omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem StackPost.transfer (h : StackPost m key y) (matchView : PrepCert.Matches y (PrepCert.project s.cpu))
    (fixed : PrepJoin.Fixed s.cpu) (df : DirectionFlagClear s.cpu.RFLAGS)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩) : AtClear m key s := by
  have regs : s.cpu.GPR = y.regs := matchView.regs
  refine ⟨⟨by decide, matchView.pc.trans h.ip, ?_, ?_, ?_, ?_, df, ?_⟩,
    by rw [regs,h.sp],by rw [regs,h.dx],?_⟩
  · change s.cpu.GPR[7] = 0x1220000
    rw [regs,h.di]
  · change s.cpu.GPR[1] = 0x4000
    rw [regs,h.cx]
  · change s.cpu.GPR[0].setWidth 64 = 0
    rw [regs,h.ax]
    rfl
  · have es : s.cpu.ES = (PrepJoin.initialized c6iMetalLayout).ES :=
      congrArg (fun z : X86.State Unit => z.ES) fixed.eq
    rw [es]
    exact ⟨rfl,rfl⟩
  · intro p hp
    apply bank
    change 0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000 at hp
    change 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000
    omega
  · rw [← h.ram]
    exact matchView.mem

theorem AtClear.model (h : AtClear m key s) (tags : Tags l m)
    {b : PlatformState} (boot : Booted pin w e b) :
    Frame (Window 0x20d208 8) b.cpu.external s.cpu.external := by
  intro p hp
  refine (h.frame p ?_).trans (tags.model boot p hp).symm
  unfold Window at hp
  unfold PrepCert.Scratch
  omega

end Kernel.Proofs.Direct.PrepRam
