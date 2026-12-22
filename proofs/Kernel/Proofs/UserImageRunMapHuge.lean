import Kernel.Proofs.UserImageRunMapHugeEffects

namespace Kernel.Proofs.Direct.SlotModel.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable SlotMap Kernel.Spec.World
open Kernel.Proofs.Direct.UserMap (countAddr count_nat LayoutWords layoutArea)
open Kernel.Proofs.Direct.UserAlloc (cursor2M kept)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound flat large_fit)
open Kernel.Proofs.Direct.SlotModel.HighCert (PublicTrack)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def mapHugeCost (s : Fin 16) (i : Nat) (m : Ram) :=
  if UserAlloc.emptyAt m s 35 i then 54 + 6 + 2066*512 + 3 else 54

def mapHugeJournal (s : Fin 16) (i : Nat) (m : Ram) (p : Addr) (v : UInt8) :=
  UserAlloc.emptyAt m s 35 i = true ∧ Direct.HighCert.FillJournal (hugeBase s i) hugePageSize 0 p v

structure HugeMapPost (s : Fin 16) (i : Nat) (ret : Addr) (x y : View) : Prop
    extends HugeReturned ret x y, HugeEffects s i x.ram y.ram where
  layout : LayoutWords y.ram
  frame : Frame (kept s) x.ram y.ram
  above : Frame (Window 0x123fec0 0x140) x.ram y.ram

variable {s : Fin 16} {i j : Nat} {x y z : View} {m n : Ram} {p ret : Addr}
variable {w : InitialWorld} {D : Addr → Prop}

theorem mapHugeJournal.protects (hw : valid w) (hi : i < hugePages s) (m : Ram) :
    Direct.HighCert.Protects w (mapHugeJournal s i m) := by
  have safe := Direct.HighCert.safeHuge hw s ((large_fit s i).mpr hi)
  exact fun p v h => Direct.HighCert.Protects.fill safe p v h.2

theorem HugeEffects.finish (a : HugeEffects s i x.ram y.ram) (h : MappedCall s ret x)
    (hi : i < hugePages s) (pc : y.pc = 0x207a56) (sp : y.regs[4] = 0x123fe80)
    (regs : KeepsRegs [0,1,2,3,4,5,6,7,8,12,13,14,15] x.regs y.regs)
    (stack : Frame (Window 0x123fe88 56) (hugeSaved x) y.ram) :
    Cert 9 y (HugeMapPost s i ret x) := by
  refine (huge_return h pc sp regs stack).weaken ?_
  rintro z ⟨r,mem⟩
  have post : HugeEffects s i x.ram z.ram := mem.symm ▸ a
  have fr := post.outside.mono (fun _ => offHuge.kept hi)
  refine ⟨r,post,h.layout.frame (fr.mono ?_),fr,post.outside.mono (fun _ => offHuge.above hi)⟩
  intro p hp
  unfold layoutArea Window at hp
  exact Direct.UserAlloc.kept.low s (by omega) (by unfold Window; omega)

theorem huge_lookup (h : MappedCall s ret x) (ip : x.pc = 0x207930)
    (va : x.regs[6] = cursor2M i) (hi : i < hugePages s) : Cert 45 x (HugeTested s i x) :=
  (huge_save h ip va hi).bind (m := 30) fun _ g =>
    (g.check h hi).bind (m := 10) fun _ c => c.test h hi

theorem HugeTested.hit (a : HugeTested s i x y) (h : MappedCall s ret x)
    (hi : i < hugePages s) (image : UserState.Image x.ram) (back : UserRun.SlotBacked x.ram s)
    (hit : ¬UserAlloc.emptyAt x.ram s 35 i = true) : Cert 9 y (HugeMapPost s i ret x) := by
  have post : HugeEffects s i x.ram y.ram := by
    rw [a.mem]
    exact HugeEffects.present hi image back hit
  exact post.finish h hi (a.pc.trans (ite_eq_right hit)) a.sp (a.regs.mono (by simp))
    (by rw [a.mem]; exact Frame.refl _)

theorem HugeZeroCall.publish (a : HugeZeroCall s i x y) (h : MappedCall s ret x)
    (hi : i < hugePages s) (image : UserState.Image x.ram)
    (hole : UserAlloc.emptyAt x.ram s 35 i = true)
    (b : Direct.HighCopy.HugePost 0x123fe70 s (hugeBase s i) y z) :
    Cert 12 z (HugeMapPost s i ret x) := by
  refine (a.install hi b).bind (m := 9) fun u q => ?_
  have regs := a.regs.trans (b.regs.mono (by simp))
  have sp := (q.regs 4 (by decide) (by decide)).trans b.sp
  exact (a.effects hi image hole b q.update).finish h hi q.pc_eq sp
    (regs.trans (q.regs.mono (by simp))) (a.savedStack hi b q.update)

end Kernel.Proofs.Direct.SlotModel.UserImage
