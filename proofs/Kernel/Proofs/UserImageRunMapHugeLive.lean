import Kernel.Proofs.UserImageRunMapHugeValues
import Kernel.Proofs.UserImageRunActual

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap Kernel.Spec.World
open Kernel.Proofs.Direct.UserMap (countAddr LayoutWords layoutArea)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound flat flat_inside protected_frame reads_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure HugeLive (w : InitialWorld) (s : Fin 16) (i : Nat) (ret : Addr) (x z : View) : Prop
    extends HugeReturned ret x z where
  frame : Frame (fun p => Resume.StableByte w p ∧ offHuge s i p) x.ram z.ram
  above : Frame (Window 0x123fec0 0x140) x.ram z.ram
  image : UserState.Image z.ram
  back : UserRun.SlotBacked z.ram s
  layout : LayoutWords z.ram
  word : WordAt z.ram (flat s 35 i) (hugeBase s i ||| 0xe7)
  count : memLoad z.ram (countAddr s) 64 = if UserAlloc.emptyAt x.ram s 35 i then
    UserAlloc.install2M (memLoad x.ram (countAddr s) 64) else memLoad x.ram (countAddr s) 64
  cleared : UserAlloc.emptyAt x.ram s 35 i = true →
    Bytes z.ram (hugeBase s i).toNat hugePageSize (fun _ => 0)
  existing : ¬UserAlloc.emptyAt x.ram s 35 i = true →
    Frame (fun p => Resume.StableByte w p ∧ ¬Window 0x123fe80 56 p) x.ram z.ram
  values : HugeValues s i x.ram z.ram

variable {s : Fin 16} {i : Nat} {x y z : View} {ret : Addr}
variable {w : InitialWorld} {D : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem HugeReturned.actual (r : HugeReturned ret x y) (rel : Direct.HighCert.Matches D y z) :
    HugeReturned ret x z := by
  exact ⟨rel.pc.trans r.pc,by rw [rel.regs,r.sp],by rw [rel.regs,r.ax],
    by rw [rel.regs]; exact r.regs⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem HugeMapped.actual (post : HugeMapped s i ret x y) (hw : valid w)
    (hi : i < hugePages s) (rel : Direct.HighCert.Matches D y z)
    (fr : Frame (Resume.StableByte w) y.ram z.ram) : HugeLive w s i ret x z := by
  have fixed := protected_frame hw fr
  have pages : Frame (SlotInit.pages s) y.ram z.ram :=
    fixed.mono (fun p hp => .inl (UserState.pages_area s p hp))
  have slot : Frame (c6iMetalLayout.slotRange s).contains y.ram z.ram :=
    (reads_frame hw fr s).mono (fun _ hp => .inl hp)
  have cnt : Inside Inputs (countAddr s) 8 := (UserAlloc.counter_workspace s).mono
    (fun _ => Workspace.input)
  have entry := flat_inside s (.inr rfl) (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  refine ⟨post.toHugeReturned.actual rel,
    Frame.trans (post.outside.mono fun _ h => h.2) (fr.mono fun _ h => h.1),
    post.above.trans (rel.direct.mem.mono ?_),post.image.frame fixed,post.back.frame slot,
    post.layout.frame (rel.direct.mem.mono ?_),post.word.frame pages entry.byte,
    (rel.direct.mem.load cnt).trans post.count,?_,?_,?_⟩
  · intro p hp
    apply Workspace.input
    unfold Window at hp
    exact .inr (.inl ⟨by omega,by omega⟩)
  · intro p hp
    unfold layoutArea Window at hp
    unfold Inputs inData
    omega
  · intro hole
    exact (post.cleared hole).frame slot (by have := (hugeSlice hi).high.hi; omega)
      (fun _ hp => (hugeSlice hi).member hp)
  · intro hit
    have no : Frame (fun p => ¬Window 0x123fe80 56 p) x.ram y.ram := by
      rw [post.existing hit]
      exact hugeSaved_frame x
    exact Frame.trans (no.mono fun _ hp => hp.2) (fr.mono fun _ hp => hp.1)
  · intro t a u
    exact ((post.image.focus t).value_frame (reads_frame hw fr t)).trans (post.values t a u)

end Kernel.Proofs.Direct.SlotModel.UserImage
